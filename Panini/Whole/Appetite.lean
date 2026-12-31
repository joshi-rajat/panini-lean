import Panini.Certified.Numerals
import Panini.Certified.SecondaryQualities
import Panini.Whole.Pass

/-!
# Identifying the referent and recovering a marked taddhita

A single lexical key, a technical sup name (possibly syncretic), and
alternative analyses of its use feed a stem generator and an inverse
reader. Each reading is a separate hypothesis about that same source.
The order of the hypotheses conveys no priority. A bare key has no sup
field. This convention covers particles and the stipulated names. For
uṣṇikā, anna is the gruel ingredient key as in B105, not a claim of a
regular derivation from anna. The compound key is the join of its
unsandhied constituents. For text citation use the normalized quotation
and body in the same segmentation. We assume the paraphrase is connected
and the taddhita alternative has been taken.

Kāśikā 5.2.61–79, including ādyūna in 67, the two designations in 71,
the optional length in 74, the ordered assignments in 76 and the examples
of 77 (also 54–55 for the inner ordinal)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
Bālamanoramā on the instrumental of text learning and loss of the
ordinal formative, retaining the outer kan
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.77.htm

The lexical range is deliberately that of the worked stems below.
We exclude the ordinary 5.2.60 fallbacks, further gaṇa members, other
svāṅgas, other ordinals, the separate learner supplement, accent,
external sandhi and inflection. A missing result only concerns this range.
-/

namespace Panini.Whole.Appetite
open Batch Certified
open Numerals
open SecondaryQualities
open B063 (Case Count)

/-- The referent can be the desire itself, its agent or neither. -/
inductive Focus where
  | event | person | other
  deriving DecidableEq

inductive Sense where
  | cited (quote body : List String) (genre : Passage.Genre) (target : B106.Vibhakti)
  | skill
  | desire (focus : Focus)
  | absorbed (hunger : Bool)
  | born (denotation : Denotation) (defects : Nat)
  | taking (compulsory : Bool)
  | removed (denotation : Denotation) (elapsed recentLimit : Nat)
  | designation (asName : Bool) (referent : Formations.Denotation)
  | doing (role : Formations.Role) (habit : Bool) (manner : B105.Manner)
  | exceeds (parts : List String) (role : Formations.Role) (amount standard : Nat)
  | seeking (means : Denotation)
  | grasping (inner : Case) (completion : Completion) (use : Formations.Acquisition)
  | leads (chief : String) (target : Case)
  | binds (fetters : List String) (species : B105.Species) (young : Bool) (target : Case)
  deriving DecidableEq

structure Request where
  key : String
  marker : Option String
  readings : List Sense

abbrev Cell := Option (Case × Count)

/-- The default dative never enters any construction that needs a case.
Bare constructions check for absence of the cell separately. -/
def source (z : Cell) : Case := (z.map Prod.fst).getD .dat

def as105 : Case → B105.Vibhakti
  | .nom => .nom | .acc => .acc | .instr => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def as106 : Case → B106.Vibhakti
  | .nom => .nom | .acc => .acc | .instr => .instr | .gen => .gen | .loc => .loc
  | _ => .other

theorem acc105 (c : Case) : as105 c = .acc ↔ c = .acc := by cases c <;> decide
theorem instr105 (c : Case) : as105 c = .instr ↔ c = .instr := by cases c <;> decide
theorem nom106 (c : Case) : as106 c = .nom ↔ c = .nom := by cases c <;> decide

/-- A trace preserves the marked affix even when two endings have the
same audible -ika. The last two alternatives distinguish the *inner*
ordinal, for which the outer kan is the same. -/
inductive Edit where
  | kan | vun | aN | thak | thanj | feminine | dropMember | lengthen | keepTiya | loseTiya
  deriving DecidableEq, Repr

def emit (b : Bool) (e : Edit) : List Edit := if b then [e] else []

@[simp] theorem emitted (b : Bool) (e f : Edit) :
    e ∈ emit b f ↔ b = true ∧ e = f := by cases b <;> simp [emit]

/-! The two textual exceptions are restricted to two keys apiece.
The text may be arbitrarily long. Occurrence is contiguous. -/
def cite (w : String) (c : Case) (q b : List String) (g : Passage.Genre)
    (t : B106.Vibhakti) : List Edit :=
  let a : Passage.Query := ⟨g,q,b,as106 c,t,.aN,.explicitBeing⟩
  let h := w == String.join q
  emit (h && ["vimukta","devāsura"].contains w &&
    Passage.check [.chapter,.lesson]
      (fun s => Possession.gate (Passage.vimuktaWords.contains s) [.aN]) a) .aN ++
  emit (h && ["goṣada","iṣetvā"].contains w &&
    Passage.check [.chapter,.lesson]
      (fun s => Possession.gate (Passage.gosadaWords.contains s) [.vun])
        {a with result := .vun}) .vun

def Citation (w : String) (c : Case) (q b : List String) (g : Passage.Genre)
    (t : B106.Vibhakti) (e : Edit) : Prop :=
  w = String.join q ∧ c = .nom ∧ (t = .gen ∨ t = .loc) ∧ q ≠ [] ∧
  (∃ l r, l ++ (q ++ r) = b) ∧ (g = .chapter ∨ g = .lesson) ∧
  (((w = "vimukta" ∨ w = "devāsura") ∧ e = .aN) ∨
   ((w = "goṣada" ∨ w = "iṣetvā") ∧ e = .vun))

theorem cite_iff (w : String) (c : Case) (q b : List String) (g : Passage.Genre)
    (t : B106.Vibhakti) (e : Edit) : e ∈ cite w c q b g t ↔ Citation w c q b g t e := by
  have v (a : w = String.join q) (h : w = "vimukta" ∨ w = "devāsura") :
      Passage.Vimukta (String.join q) := by
    rw [← a]
    exact h.elim Or.inl (fun d => Or.inr (Or.inl d))
  have u (a : w = String.join q) (h : w = "goṣada" ∨ w = "iṣetvā") :
      Passage.Gosada (String.join q) := by
    rw [← a]
    exact h.elim Or.inl (fun d => Or.inr (Or.inl d))
  have one : ∃ n : Nat, 1 = n+1 := ⟨0,rfl⟩
  simp only [cite,List.mem_append,emitted,Bool.and_eq_true,
    Passage.exactVimukta.iff_spec,Passage.exactGosada.iff_spec]
  simp [Citation,
    Passage.Lesson,Passage.Mention,Possession.Appropriate,one,nom106,and_assoc]
  constructor
  · rintro (⟨a,h,n,p,k,j,g',_,r⟩ | ⟨a,h,n,p,k,j,g',_,r⟩)
    · exact ⟨a,n,p,k,j,g',Or.inl ⟨h,r⟩⟩
    · exact ⟨a,n,p,k,j,g',Or.inr ⟨h,r⟩⟩
  · rintro ⟨a,n,p,k,j,g',h⟩
    rcases h with ⟨l,r⟩ | ⟨l,r⟩
    · exact Or.inl ⟨a,l,n,p,k,j,g',v a l,r⟩
    · exact Or.inr ⟨a,l,n,p,k,j,g',u a l,r⟩

/-! The competency test and both senses of wanting share a lexical
key. Bare particles cannot be substituted for a locative argument. -/
def expert (w : String) (c : Case) : List Edit :=
  let a : Expression := ⟨w,c,.skill,.other,false,false,false,false,false⟩
  emit (prescribes .path ⟨a,.add "vun"⟩) .vun ++
  emit (["ākarṣa","tsaru"].contains w && prescribes .akarsa ⟨a,.add "kan"⟩) .kan

def Expert (w : String) (c : Case) (e : Edit) :=
  (c = .loc ∧ w = "pathin" ∧ e = .vun) ∨
  ((w = "ākarṣa" ∨ w = "tsaru") ∧ c = .loc ∧ e = .kan)

theorem expert_iff (w : String) (c : Case) (e : Edit) :
    e ∈ expert w c ↔ Expert w c e := by
  simp [expert,Expert,exactPath.iff_spec,exactSkill.iff_spec,pathSpec,skillSpec,and_assoc]
  constructor
  · rintro (h | ⟨p,l,_,r⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,l,r⟩
  · rintro (h | ⟨p,l,r⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,l,p.elim Or.inl (fun d => Or.inr (Or.inl d)),r⟩

def wanting (w : String) (z : Cell) (f : Focus) : List Edit :=
  let a : Expression := {
    word := w, source := source z,
    link := if f == .event then .desireItself else .desiringAgent}
  let r : Formations.Role := if f == .person then .agent else .other
  emit (prescribes .desire ⟨a,.add "kan"⟩) .kan ++
  emit (z.isNone && (Formations.lover ⟨w,r,true,⟨.kan,"anuka"⟩⟩ ||
    Formations.lover ⟨w,r,true,⟨.kan,"abhika"⟩⟩)) .kan ++
  emit (z.isNone && Formations.lover ⟨w,r,true,⟨.kan,"abhīka"⟩⟩) .lengthen

def Longing (w : String) (z : Cell) (f : Focus) (e : Edit) : Prop :=
  match f with
  | .event => source z = .loc ∧ (w = "dhana" ∨ w = "hiraṇya") ∧ e = .kan
  | .person => (z = none ∧ (w = "anu" ∨ w = "abhi") ∧ e = .kan) ∨
               (z = none ∧ w = "abhi" ∧ e = .lengthen)
  | .other => False

theorem wanting_iff (w : String) (z : Cell) (f : Focus) (e : Edit) :
    e ∈ wanting w z f ↔ Longing w z f e := by
  cases f <;> simp [wanting,Longing,Numerals.exactDesire.iff_spec,desireSpec,
    Formations.exactDesire.iff_spec,Formations.Wishing,B105.Form.mk.injEq,and_assoc]

def body (w : String) : Denotation :=
  if w == "udara" || w == "keśa" then .simpleBodyPart
  else if w == "dantauṣṭha" || w == "keśanakha" then .bodyPartGroup else .other

def occupied (w : String) (c : Case) (h : Bool) : List Edit :=
  let a : Expression := {
    word := w,source := c,link := .preoccupation,
    denotes := body w,hungerDistress := h}
  let specific := prescribes .belly ⟨a,.add "ṭhak"⟩
  if specific then [.thak] else emit (prescribes .limbs ⟨a,.add "kan"⟩) .kan

def Occupied (w : String) (c : Case) (h : Bool) (e : Edit) : Prop :=
  c = .loc ∧ (w = "udara" ∨ w = "keśa" ∨ w = "dantauṣṭha" ∨ w = "keśanakha") ∧
  e = (if w = "udara" ∧ h = true then .thak else .kan)

theorem occupied_iff (w : String) (c : Case) (h : Bool) (e : Edit) :
    e ∈ occupied w c h ↔ Occupied w c h e := by
  have ordinary : body w = .simpleBodyPart ∨ body w = .bodyPartGroup ↔
      w = "udara" ∨ w = "keśa" ∨ w = "dantauṣṭha" ∨ w = "keśanakha" := by
    unfold body
    split <;> rename_i a
    · simp at a
      rcases a with rfl | rfl <;> simp
    · simp at a
      simp [a.1,a.2]
      split <;> rename_i b <;> simp_all
      exact fun h => b.resolve_left h
  simp only [occupied,exactBelly.iff_spec,bellySpec,exactLimbs.iff_spec,limbsSpec,
    ordinary,Occupied]
  by_cases u : w = "udara"
  · subst w
    have b : body "udara" = .simpleBodyPart := rfl
    by_cases l : c = .loc <;> cases h <;> simp [l,b,exactLimbs.iff_spec,limbsSpec]
  · simp [u,and_assoc,exactLimbs.iff_spec,limbsSpec,ordinary]

/-! Both the input of the inner ordinal and the case of the *outer*
expression are checked. A successful tīya derivation is the only source
of an ordinal plan in this fragment. -/
def innerPlan (w : String) (i : Case) (m : Completion) : Option B104.Plan :=
  let b : Base := {
    lemma := w,kind := .cardinal (if w == "dvi" then 2 else 3),
    source := i,meaning := m}
  if tiya false ⟨b,⟨"dvi",.none,"tīya"⟩⟩ || tiya true ⟨b,⟨"tṛi",.none,"tīya"⟩⟩
  then some .tiya else none

theorem inner_iff (w : String) (i : Case) (m : Completion) :
    innerPlan w i m = some .tiya ↔
    i = .gen ∧ m = .completesCount ∧ (w = "dvi" ∨ w = "tri") := by
  simp [innerPlan,exactSecond.iff_spec,exactThird.iff_spec,secondSpec,thirdSpec,
    ordinalContext,and_assoc,← and_or_left]
  intro _ _
  by_cases d : w = "dvi" <;> simp [d]

def study (w : String) (c i : Case) (m : Completion) (u : Formations.Acquisition) :=
  let q : Formations.Portion → Formations.Lesson :=
    fun p => ⟨w,as105 c,u,innerPlan w i m,(w,[p,.outer .kan])⟩
  emit (Formations.learn (q (.ordinal .tiya))) .keepTiya ++
  emit (Formations.learn (q (.luk .tiya))) .loseTiya

def Study (w : String) (c i : Case) (m : Completion) (u : Formations.Acquisition)
    (e : Edit) : Prop :=
  c = .instr ∧ u = .learningText ∧ i = .gen ∧ m = .completesCount ∧
  (w = "dvi" ∨ w = "tri") ∧ (e = .keepTiya ∨ e = .loseTiya)

-- connects: Panini.Certified.Numerals | Panini.Certified.SecondaryQualities | study_iff | The inner genitive tīya analysis supplies the plan for both histories of instrumental text learning.
theorem study_iff (w : String) (c i : Case) (m : Completion)
    (u : Formations.Acquisition) (e : Edit) : e ∈ study w c i m u ↔ Study w c i m u e := by
  simp [study,Study,Formations.exactLearning.iff_spec,instr105,inner_iff,and_assoc,
    ← and_or_left]

/-! The remaining contexts use the same key and the same recovered case.
The denotation of a figurative means must agree with its lexical form.
For a restraint we check actual membership, allowing other restraints.
For removal we use elapsed time and a contextual strict recency bound. -/
def edits (w : String) (z : Cell) : Sense → List Edit
  | .cited q b g t => cite w (source z) q b g t
  | .skill => expert w (source z)
  | .desire f => wanting w z f
  | .absorbed h => occupied w (source z) h
  | .born d n =>
    let a : Expression := {
      word := w,source := source z,link := .bornWith,denotes := d,flawless := n == 0}
    emit (prescribes .excellence ⟨a,.add "kan"⟩) .kan
  | .taking must =>
    let a : Expression := {word := w,source := source z,link := .taking,necessary := must}
    emit (prescribes .share ⟨a,.add "kan"⟩) .kan
  | .removed d t lim =>
    let a : Expression := {
      word := w,source := source z,link := .removed,denotes := d,recent := decide (t < lim)}
    emit (prescribes .fabric ⟨a,.add "kan"⟩) .kan
  | .designation named d =>
    emit (z.isNone && w == "brāhmaṇa" &&
      Formations.special ⟨named,d,⟨.kan,"brāhmaṇaka"⟩⟩) .kan ++
    emit (z.isNone && w == "anna" &&
      Formations.special ⟨named,d,⟨.kan,"uṣṇikā"⟩⟩) .feminine
  | .doing r habit m =>
    let test := fun s => Formations.working
      ⟨w,as105 (source z),r,habit,m,⟨.kan,s⟩⟩
    emit (test "śītaka" || test "uṣṇaka") .kan
  | .exceeds parts r n lo =>
    emit (z.isNone && w == String.join parts &&
      Formations.additional ⟨parts,r,decide (lo < n),⟨.kan,"adhika"⟩⟩) .dropMember
  | .seeking d =>
    let a : Expression := {word := w,source := source z,link := .seeksBy,denotes := d}
    emit (prescribes .indirect ⟨a,.add "kan"⟩) .kan ++
    emit (prescribes .harshOrFeigned ⟨a,.add "ṭhak"⟩) .thak ++
    emit (prescribes .harshOrFeigned ⟨a,.add "ṭhañ"⟩) .thanj
  | .grasping i m u => study w (source z) i m u
  | .leads chief t =>
    let a : Expression := {
      word := w,source := source z,link := if w == chief then .chiefOfGroup else .other}
    emit (t == .gen && ["devadatta","yajñadatta"].contains w &&
      prescribes .chief ⟨a,.add "kan"⟩) .kan
  | .binds fetters sp young t =>
    let a : Expression := {
      word := w,source := source z,link := .restrains,denotes := .woodenHobble,
      youngCamel := sp == .camel && young}
    emit (t == .gen && fetters.contains w && prescribes .restraint ⟨a,.add "kan"⟩) .kan

/-- A relation on evidence and edits. No acceptance test or enumeration
of candidate suffixes is used in its definition. -/
def License (w : String) (z : Cell) (r : Sense) (e : Edit) : Prop :=
  match r with
  | .cited q b g t => Citation w (source z) q b g t e
  | .skill => Expert w (source z) e
  | .desire f => Longing w z f e
  | .absorbed h => Occupied w (source z) h e
  | .born d n => source z = .instr ∧ w = "sasya" ∧ d = .excellence ∧ n = 0 ∧ e = .kan
  | .taking must => source z = .acc ∧ w = "aṃśa" ∧ must = true ∧ e = .kan
  | .removed d t lim => source z = .abl ∧ w = "tantra" ∧ d = .loom ∧ t < lim ∧ e = .kan
  | .designation named d =>
    (z = none ∧ w = "brāhmaṇa" ∧ named = true ∧ d = .region true true ∧ e = .kan) ∨
    (z = none ∧ w = "anna" ∧ named = true ∧ d = .gruel true ∧ e = .feminine)
  | .doing role habit pace =>
    source z = .acc ∧ role = .agent ∧ habit = true ∧
    ((pace = .slow ∧ w = "śīta") ∨ (pace = .quick ∧ w = "uṣṇa")) ∧ e = .kan
  | .exceeds parts role n lo =>
    z = none ∧ w = String.join parts ∧ lo < n ∧ (role = .agent ∨ role = .object) ∧
    parts = ["adhi","ārūḍha"] ∧ e = .dropMember
  | .seeking d =>
    source z = .instr ∧
      ((w = "pārśva" ∧ d = .crookedMeans ∧ e = .kan) ∨
       (w = "ayaḥśūla" ∧ d = .harshMeans ∧ e = .thak) ∨
       (w = "daṇḍājina" ∧ d = .pretence ∧ e = .thanj))
  | .grasping i m u => Study w (source z) i m u e
  | .leads chief t =>
    t = .gen ∧ (w = "devadatta" ∨ w = "yajñadatta") ∧
    source z = .nom ∧ w = chief ∧ e = .kan
  | .binds fetters sp young t =>
    t = .gen ∧ w ∈ fetters ∧ source z = .nom ∧ w = "śṛṅkhala" ∧
    sp = .camel ∧ young = true ∧ e = .kan

theorem edits_iff (w : String) (z : Cell) (r : Sense) (e : Edit) :
    e ∈ edits w z r ↔ License w z r e := by
  cases r with
  | cited q b g t => exact cite_iff w (source z) q b g t e
  | skill => exact expert_iff w (source z) e
  | desire f => exact wanting_iff w z f e
  | absorbed h => exact occupied_iff w (source z) h e
  | born d n => simp [edits,License,exactQuality.iff_spec,qualitySpec,and_assoc]
  | taking a => simp [edits,License,exactShare.iff_spec,shareSpec,and_assoc]
  | removed d t l => simp [edits,License,exactFabric.iff_spec,fabricSpec,and_assoc]
  | designation n d =>
    simp [edits,License,Formations.exactNamed.iff_spec,B105.Form.mk.injEq,and_assoc]
  | doing role h m =>
    simp [edits,License,Formations.exactPace.iff_spec,Formations.Worker,acc105,
      B105.Form.mk.injEq,and_assoc,← and_or_left]
  | exceeds p role n l =>
    simp [edits,License,Formations.exactExcess.iff_spec,and_assoc]
  | seeking d =>
    simp [edits,License,exactIndirect.iff_spec,exactMethods.iff_spec,indirectSpec,
      methodsSpec,and_assoc,or_assoc,← and_or_left]
  | grasping i m u => exact study_iff w (source z) i m u e
  | leads h t =>
    by_cases same : w = h <;> simp [edits,License,exactChief.iff_spec,chiefSpec,same,and_assoc]
  | binds f s y t =>
    simp [edits,License,exactRestraint.iff_spec,restraintSpec,and_assoc]

/-! Recovery begins at an unambiguous lexical key, possibly ambiguous
sup name, and any number of independently proposed interpretations.
Every hypothesis retains its own case and its own alternative edit. -/
def cells : Option String → List Cell
  | none => [none]
  | some s => (B063.readSup s).map some

def Compatible (m : Option String) (z : Cell) : Prop :=
  match z with
  | none => m = none
  | some (c,n) => m = some (B063.sup c n)

theorem cells_iff (m : Option String) (z : Cell) : z ∈ cells m ↔ Compatible m z := by
  cases z with
  | none => cases m <;> simp [cells,Compatible]
  | some cn =>
    obtain ⟨c,n⟩ := cn
    cases m <;> simp [cells,Compatible,B063.readSupIff,eq_comm]

abbrev Path := Sense × Cell × Edit

def plans (x : Request) : List Path :=
  x.readings.flatMap fun r =>
    (cells x.marker).flatMap fun z =>
      (edits x.key z r).map fun e => (r,z,e)

def Supported (x : Request) (p : Path) :=
  p.1 ∈ x.readings ∧ Compatible x.marker p.2.1 ∧ License x.key p.2.1 p.1 p.2.2

-- connects: Panini.Batch.B063 | Panini.Certified.Numerals | plans_iff | Recover every case-number analysis of the same sup name, keeping only the edits supported by its particular interpretation.
theorem plans_iff (x : Request) (p : Path) : p ∈ plans x ↔ Supported x p := by
  obtain ⟨r,z,e⟩ := p
  simp [plans,Supported,cells_iff,edits_iff]
  constructor
  · rintro ⟨_,h,_,c,_,l,rfl,rfl,rfl⟩
    exact ⟨h,c,l⟩
  · rintro ⟨h,c,l⟩
    exact ⟨r,h,z,c,e,l,rfl,rfl,rfl⟩

/-! Realization works only on the keys admitted by License. Special
changes apply to the effective base *before* attaching the same ka.
In the retained third ordinal, the intermediate tṛi has contracted to
tṛ. With luk we return to tri, never adding ka to bare tṛ. -/
structure Word where
  affix : String
  stem : String
  deriving DecidableEq, Repr

def realize (w : String) : Edit → Word
  | .kan => ⟨"kan",w ++ "ka"⟩
  | .vun => ⟨"vun",w.dropRight (if w == "pathin" then 2 else 1) ++ "aka"⟩
  | .aN => ⟨"aṇ",if w == "vimukta" then "vai" ++ w.drop 2 else "dai" ++ w.drop 2⟩
  | .thak => ⟨"ṭhak",(if w == "udara" then "au" else "ā") ++ (w.drop 1).dropRight 1 ++ "ika"⟩
  | .thanj => ⟨"ṭhañ","dā" ++ (w.drop 2).dropRight 1 ++ "ika"⟩
  | .feminine => ⟨"kan","uṣṇ" ++ "ikā"⟩
  | .dropMember => ⟨"kan",w.dropRight "ārūḍha".length ++ "ka"⟩
  | .lengthen => ⟨"kan",w.dropRight 1 ++ "īka"⟩
  | .keepTiya => ⟨"kan",(if w == "tri" then "tṛ" else w) ++ "tīya" ++ "ka"⟩
  | .loseTiya => ⟨"kan",w ++ "ka"⟩

/-- Every special realization has an independently bounded lexical domain. -/
def Host (w : String) : Edit → Prop
  | .kan => True
  | .vun => w = "pathin" ∨ w = "goṣada" ∨ w = "iṣetvā"
  | .aN => w = "vimukta" ∨ w = "devāsura"
  | .thak => w = "udara" ∨ w = "ayaḥśūla"
  | .thanj => w = "daṇḍājina"
  | .feminine => w = "anna"
  | .dropMember => w = "adhiārūḍha"
  | .lengthen => w = "abhi"
  | .keepTiya | .loseTiya => w = "dvi" ∨ w = "tri"

theorem host {w : String} {z : Cell} {r : Sense} {e : Edit}
    (h : License w z r e) : Host w e := by
  cases r with
  | cited q b g t =>
    rcases h with ⟨_,_,_,_,_,_,⟨p,rfl⟩ | ⟨p,rfl⟩⟩
    · exact p
    · exact Or.inr p
  | skill =>
    rcases h with ⟨_,p,rfl⟩ | ⟨_,_,rfl⟩
    · exact Or.inl p
    · trivial
  | desire f =>
    cases f with
    | event => obtain ⟨_,_,rfl⟩ := h; trivial
    | person =>
      rcases h with ⟨_,_,rfl⟩ | ⟨_,p,rfl⟩
      · trivial
      · exact p
    | other => exact False.elim h
  | absorbed a =>
    obtain ⟨_,_,rfl⟩ := h
    split
    · rename_i j
      exact Or.inl j.1
    · trivial
  | born d n => obtain ⟨_,_,_,_,rfl⟩ := h; trivial
  | taking m => obtain ⟨_,_,_,rfl⟩ := h; trivial
  | removed d a b => obtain ⟨_,_,_,_,rfl⟩ := h; trivial
  | designation n d =>
    rcases h with ⟨_,_,_,_,rfl⟩ | ⟨_,p,_,_,rfl⟩
    · trivial
    · exact p
  | doing r a m => obtain ⟨_,_,_,_,rfl⟩ := h; trivial
  | exceeds p r n l =>
    obtain ⟨_,p,_,_,rfl,rfl⟩ := h
    exact p
  | seeking d =>
    rcases h with ⟨_,⟨_,_,rfl⟩ | ⟨p,_,rfl⟩ | ⟨p,_,rfl⟩⟩
    · trivial
    · exact Or.inr p
    · exact p
  | grasping i m u => rcases h with ⟨_,_,_,_,p,rfl | rfl⟩ <;> exact p
  | leads a b => obtain ⟨_,_,_,_,rfl⟩ := h; trivial
  | binds f s y t => obtain ⟨_,_,_,_,_,_,rfl⟩ := h; trivial

/-- Direct stem witnesses, independent of the string edits above. -/
def Spelling (w : String) (u : Word) : Edit → Prop
  | .kan => u = ⟨"kan",w ++ "ka"⟩
  | .vun =>
    (w = "pathin" ∧ u = ⟨"vun","pathaka"⟩) ∨
    (w = "goṣada" ∧ u = ⟨"vun","goṣadaka"⟩) ∨
    (w = "iṣetvā" ∧ u = ⟨"vun","iṣetvaka"⟩)
  | .aN =>
    (w = "vimukta" ∧ u = ⟨"aṇ","vaimukta"⟩) ∨
    (w = "devāsura" ∧ u = ⟨"aṇ","daivāsura"⟩)
  | .thak =>
    (w = "udara" ∧ u = ⟨"ṭhak","audarika"⟩) ∨
    (w = "ayaḥśūla" ∧ u = ⟨"ṭhak","āyaḥśūlika"⟩)
  | .thanj => u = ⟨"ṭhañ","dāṇḍājinika"⟩
  | .feminine => u = ⟨"kan","uṣṇikā"⟩
  | .dropMember => u = ⟨"kan","adhika"⟩
  | .lengthen => u = ⟨"kan","abhīka"⟩
  | .keepTiya =>
    (w = "dvi" ∧ u = ⟨"kan","dvitīyaka"⟩) ∨
    (w = "tri" ∧ u = ⟨"kan","tṛtīyaka"⟩)
  | .loseTiya =>
    (w = "dvi" ∧ u = ⟨"kan","dvika"⟩) ∨
    (w = "tri" ∧ u = ⟨"kan","trika"⟩)

theorem spelling_iff {w : String} {e : Edit} (h : Host w e) (u : Word) :
    u = realize w e ↔ Spelling w u e := by
  cases e <;> simp only [Host] at h
  · rfl
  · rcases h with rfl | rfl | rfl <;> simp [Spelling] <;> rfl
  · rcases h with rfl | rfl <;> simp [Spelling] <;> rfl
  · rcases h with rfl | rfl <;> simp [Spelling] <;> rfl
  · subst w; rfl
  · subst w; rfl
  · subst w; rfl
  · subst w; rfl
  · rcases h with rfl | rfl <;> simp [Spelling] <;> rfl
  · rcases h with rfl | rfl <;> simp [Spelling] <;> rfl

def generate (x : Request) : List (Path × Word) :=
  (plans x).map fun p => (p,realize x.key p.2.2)

def Derives (x : Request) (p : Path) (u : Word) :=
  Supported x p ∧ Spelling x.key u p.2.2

-- connects: Panini.Certified.Numerals | Panini.Certified.SecondaryQualities | complete | The shared sup analysis selects the referent, resolves the belly exception and ordinal loss, and realizes precisely the surviving marked histories.
theorem complete (x : Request) (p : Path) (u : Word) :
    (p,u) ∈ generate x ↔ Derives x p u := by
  simp only [generate,List.mem_map,Prod.mk.injEq,plans_iff,Derives]
  constructor
  · rintro ⟨_,a,rfl,rfl⟩
    exact ⟨a,(spelling_iff (host a.2.2) _).mp rfl⟩
  · rintro ⟨a,b⟩
    exact ⟨p,a,rfl,((spelling_iff (host a.2.2) _).mpr b).symm⟩

/-- Every supported analysis continues to exactly one stem, including
each edit permitted by an optionality rule. -/
theorem continues (x : Request) (p : Path) (h : Supported x p) :
    ∃ u, (p,u) ∈ generate x ∧ ∀ v, (p,v) ∈ generate x → v = u := by
  refine ⟨realize x.key p.2.2, ?_, ?_⟩
  · exact (complete _ _ _).mpr ⟨h,(spelling_iff (host h.2.2) _).mp rfl⟩
  · intro v hv
    exact (spelling_iff (host h.2.2) v).mpr ((complete _ _ _).mp hv).2

def grammar : Pass Request Path Word where
  accepts x := ∃ p, Supported x p
  allows := Derives
  run := generate
  checked := complete
  progress := by
    intro x
    constructor
    · rintro ⟨p,h⟩
      obtain ⟨u,a,_⟩ := continues x p h
      exact ⟨p,u,(complete _ _ _).mp a⟩
    · rintro ⟨p,_,h,_⟩
      exact ⟨p,h⟩

theorem productive (x : Request) : (∃ p, Supported x p) ↔ generate x ≠ [] :=
  grammar.productive x

def recover (x : Request) (stem : String) : List (Path × Word) :=
  (grammar.run x).filter fun row => row.2.stem == stem

theorem recover_iff (x : Request) (stem : String) (p : Path) (u : Word) :
    (p,u) ∈ recover x stem ↔ Derives x p u ∧ u.stem = stem := by
  simp [recover,grammar,complete]

/-- All semantic hypotheses, including unknown or distracting readings,
are allowed in the list. Only these two histories can survive for udara. -/
theorem belly_history (z : Cell) (r : Sense) (e : Edit) :
    License "udara" z r e ↔ source z = .loc ∧
    ((r = .absorbed true ∧ e = .thak) ∨ (r = .absorbed false ∧ e = .kan)) := by
  cases r <;> simp [License,Citation,Expert,Occupied,Study]
  · rename_i f
    cases f <;> simp [Longing]
  · rename_i h
    cases h <;> simp
  · rintro _ a _ _ rfl
    exact absurd a (by decide)

/-- Inverting the stem recovers a semantic distinction as well as the
marked suffix. This remains true in the presence of *any* other readings. -/
theorem hunger_iff (m : Option String) (rs : List Sense) (z : Cell)
    (r : Sense) (e : Edit) (u : Word) :
    ((r,z,e),u) ∈ recover ⟨"udara",m,rs⟩ "audarika" ↔
    .absorbed true ∈ rs ∧ Compatible m z ∧ source z = .loc ∧
    r = .absorbed true ∧ e = .thak ∧ u = ⟨"ṭhak","audarika"⟩ := by
  simp only [recover_iff,Derives,Supported,belly_history]
  constructor
  · rintro ⟨⟨⟨a,b,c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,s⟩,t⟩
    · exact ⟨a,b,c,rfl,rfl,by simpa [Spelling] using s⟩
    · change u = ⟨"kan","udara" ++ "ka"⟩ at s
      subst u
      exact absurd t (by decide)
  · rintro ⟨a,b,c,rfl,rfl,rfl⟩
    exact ⟨⟨⟨a,b,c,Or.inl ⟨rfl,rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩

/-- The listener can distinguish the two ordinal histories by stem
alone. The affix identity remains kan in both. -/
theorem acquisition_pair (x : Request) (z : Cell)
    (a : .grasping .gen .completesCount .learningText ∈ x.readings)
    (b : Compatible x.marker z) (c : source z = .instr)
    (h : x.key = "dvi" ∨ x.key = "tri") :
    ∃ u v : Word,
      ((.grasping .gen .completesCount .learningText,z,.keepTiya),u) ∈ generate x ∧
      ((.grasping .gen .completesCount .learningText,z,.loseTiya),v) ∈ generate x ∧
      u.affix = "kan" ∧ v.affix = "kan" ∧ u.stem ≠ v.stem := by
  refine ⟨realize x.key .keepTiya,realize x.key .loseTiya,?_,?_,rfl,rfl,?_⟩
  · apply (complete _ _ _).mpr
    exact ⟨⟨a,b,c,rfl,rfl,rfl,h,Or.inl rfl⟩,(spelling_iff (e := .keepTiya) h _).mp rfl⟩
  · apply (complete _ _ _).mpr
    exact ⟨⟨a,b,c,rfl,rfl,rfl,h,Or.inr rfl⟩,(spelling_iff (e := .loseTiya) h _).mp rfl⟩
  · rcases h with hw | hw <;> rw [hw] <;> decide

/-! Termination is structural. The sup inventory is fixed, each
interpretation makes a bounded number of nonrecursive proposals, and
the only unbounded searches are through the supplied finite data.
The bound counts histories, including any repeated input hypotheses. -/
theorem cells_bound (m : Option String) : (cells m).length ≤ 3 := by
  cases m with
  | none => decide
  | some s =>
    simp only [cells,List.length_map]
    cases h : B063.readSup s with
    | nil => decide
    | cons p ps =>
      obtain ⟨c,n⟩ := p
      have a : (c,n) ∈ B063.readSup s := by simp [h]
      obtain rfl := (B063.readSupIff s c n).mp a
      rw [← h]
      cases c <;> cases n <;> decide

theorem edits_bound (w : String) (z : Cell) (r : Sense) : (edits w z r).length ≤ 3 := by
  have one (a : Bool) (e : Edit) : (emit a e).length ≤ 3 := by cases a <;> simp [emit]
  have two (a b : Bool) (e f : Edit) : (emit a e ++ emit b f).length ≤ 3 := by
    cases a <;> cases b <;> simp [emit]
  have three (a b c : Bool) (e f g : Edit) :
      (emit a e ++ emit b f ++ emit c g).length ≤ 3 := by
    cases a <;> cases b <;> cases c <;> simp [emit]
  cases r <;> simp only [edits,cite,expert,wanting,occupied,study] <;>
    first | apply one | apply two | apply three | split <;> first | apply one | decide

private theorem expand_bound {A B : Type} (xs : List A) (f : A → List B)
    (n : Nat) (h : ∀ a, (f a).length ≤ n) :
    (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h a
    omega

theorem bound (x : Request) : (generate x).length ≤ 9 * x.readings.length := by
  simp only [generate,List.length_map,plans]
  apply expand_bound
  intro r
  apply Nat.le_trans (expand_bound _ _ 3 ?_)
  · have := cells_bound x.marker
    omega
  · intro z
    simp only [List.length_map]
    exact edits_bound _ _ _

theorem recovery_bound (x : Request) (stem : String) :
    (recover x stem).length ≤ 9 * x.readings.length :=
  Nat.le_trans (List.length_filter_le _ _) (bound x)

-- The genitive dual and the wrong referent both disappear.
example : generate ⟨"dhana",some "os",[.desire .person,.skill,.desire .event]⟩ =
    [((.desire .event,some (.loc,.du),.kan),⟨"kan","dhanaka"⟩)] := by decide

example : grammar.outputs ⟨"pathin",some "ṅi",[.desire .event,.skill]⟩ =
    [⟨"vun","pathaka"⟩] := by decide

example : grammar.outputs ⟨"tsaru",some "ṅi",[.skill]⟩ =
    [⟨"kan","tsaruka"⟩] := by decide

example : grammar.outputs ⟨"abhi",none,[.desire .event,.desire .person]⟩ =
    [⟨"kan","abhika"⟩,⟨"kan","abhīka"⟩] := by decide

example : recover ⟨"anu",none,[.desire .person]⟩ "anūka" = [] := by decide

example : recover ⟨"udara",some "os",[.absorbed false,.absorbed true,.skill]⟩ "audarika" =
    [((.absorbed true,some (.loc,.du),.thak),⟨"ṭhak","audarika"⟩)] := by decide

example : recover ⟨"udara",some "ṅi",[.absorbed true]⟩ "udaraka" = [] := by decide

example : grammar.outputs ⟨"anna",none,[.designation false (.gruel true),
    .designation true (.gruel false),.designation true (.gruel true)]⟩ =
    [⟨"kan","uṣṇikā"⟩] := by decide

example : grammar.outputs ⟨"iṣetvā",some "su",[
    .cited ["iṣe","tvā"] ["iṣe","x","tvā"] .lesson .loc,
    .cited ["iṣe","tvā"] ["x","iṣe","tvā"] .lesson .loc]⟩ =
    [⟨"vun","iṣetvaka"⟩] := by decide

example : grammar.outputs ⟨"daṇḍājina",some "ṭā",[.seeking .harshMeans,.seeking .pretence]⟩ =
    [⟨"ṭhañ","dāṇḍājinika"⟩] := by decide

example : grammar.outputs ⟨"tri",some "ṭā",[
    .grasping .gen .completesCount .takingObject,
    .grasping .acc .completesCount .learningText,
    .grasping .gen .completesCount .learningText]⟩ =
    [⟨"kan","tṛtīyaka"⟩,⟨"kan","trika"⟩] := by decide

example : generate ⟨"tri",some "ṭā",[.grasping .gen .physicalFilling .learningText,
    .grasping .gen .completesCount .learner]⟩ = [] := by decide

-- Kan resumes in the next three contexts, each with a different case.
example : grammar.outputs ⟨"sasya",some "ṭā",[.born .excellence 1,.born .excellence 0]⟩ =
    [⟨"kan","sasyaka"⟩] := by decide

example : grammar.outputs ⟨"aṃśa",some "am",[.taking false,.taking true]⟩ =
    [⟨"kan","aṃśaka"⟩] := by decide

example : generate ⟨"aṃśa",some "ṅas",[.taking true]⟩ = [] := by decide

example : generate ⟨"tantra",some "bhyām",[.removed .loom 2 2,.removed .loom 1 2]⟩ =
    [((.removed .loom 1 2,some (.abl,.du),.kan),⟨"kan","tantraka"⟩)] := by decide

example : grammar.outputs ⟨"uṣṇa",some "am",[
    .doing .agent true .literalTemperature,.doing .agent true .quick]⟩ =
    [⟨"kan","uṣṇaka"⟩] := by decide

example : grammar.outputs ⟨"adhiārūḍha",none,[
    .exceeds ["adhi","ārūḍha"] .object 4 4,.exceeds ["adhi","ārūḍha"] .object 5 4]⟩ =
    [⟨"kan","adhika"⟩] := by decide

example : grammar.outputs ⟨"devadatta",some "su",[
    .leads "yajñadatta" .gen,.leads "devadatta" .gen]⟩ =
    [⟨"kan","devadattaka"⟩] := by decide

example : grammar.outputs ⟨"śṛṅkhala",some "su",[
    .binds ["rajju"] .camel true .gen,.binds ["rajju","śṛṅkhala"] .camel true .gen]⟩ =
    [⟨"kan","śṛṅkhalaka"⟩] := by decide

end Panini.Whole.Appetite
