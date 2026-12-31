import Panini.Whole.Retention
import Panini.Certified.VowelJunctions
import Panini.Certified.FinalConsonants
import Panini.Certified.Pause
import Panini.Certified.Sibilants
import Panini.Certified.Retroflexion
import Panini.Certified.Consonants
import Panini.Grammar.Visarga

/-!
# A parent's sister in a compound or a free genitive phrase

The Kāśikā on [6.3.24](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.24.htm)
contrasts mandatory ṣ after deletion with both onsets after retention.
[6.1.111](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.111.htm)
explains the order of the joint ur substitute and the loss of final s.
The [Kāśikā on 8.3.84–85](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
takes the r-final name across the ḥ and s reflexes and excludes the free
phrase from ṣatva. Compare the [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.84.htm).
[8.4.41–43](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/)
distinguishes s before ṣ from a dental stop before ṣ. Here that contact
only becomes possible after the lexical change on the right.

Scope: ordinary contiguous speech, distinct referents, neutral kinship
reading of the genitive, one parent, nominative singular sister. Parent
citations and kin senses are lexical input. The dependency is supplied in
either orientation. We take the visible portion as of ṅas and the already
inflected nominative svasā as given. No reconstruction of the other case
forms, alternative compound analyses, accents or changes after this contact.
Segmentation and compound status are retained even in continuous speech.
-/

namespace Panini.Whole.WordRetro

open Batch Certified
open Grammar.Visarga (iast)

inductive Parent where
  | mother | father
  deriving DecidableEq

def Parent.body : Parent → String
  | .mother => "māt"
  | .father => "pit"

def Parent.key (p : Parent) := p.body ++ "ṛ"

structure Input where
  parent : Parent
  dependent : Nat
  head : Nat
  links : List (Nat × Nat)
  kin : List Nat
  left : Option B023.Vibhakti := some .gen
  right : Option B023.Vibhakti := some .nom
  number : B063.Count := .sg
  sister : String := "svasṛ"

def Eligible (x : Input) :=
  x.dependent ∈ x.kin ∧ x.head ∈ x.kin ∧ x.number = .sg ∧
  x.sister = "svasṛ" ∧ x.right = some .nom ∧ x.dependent ≠ x.head ∧
  ((x.dependent,x.head) ∈ x.links ∨ (x.head,x.dependent) ∈ x.links) ∧
  x.left = some .gen

instance eligibleDecidable (x : Input) : Decidable (Eligible x) := by
  unfold Eligible
  infer_instance

def query (x : Input) : CompoundLimits.Gen :=
  {pair := ⟨⟨x.dependent,x.parent.key,x.left⟩,⟨x.head,x.sister,x.right⟩,x.links⟩}

def frame (x : Input) :=
  x.kin.contains x.dependent && x.kin.contains x.head && x.number == .sg &&
  x.sister == "svasṛ" && x.right == some .nom

theorem domain (x : Input) :
    frame x = true ∧ CompoundLimits.Source (query x) ↔ Eligible x := by
  simp only [frame,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    CompoundLimits.Source,Coordination.Supported,query,Eligible,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,_,_,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,⟨_,h⟩,⟨_,e⟩,g,h⟩

def site (x : Input) : Retention.Site :=
  ⟨x.parent.key,x.sister,x.number,.kin,.kin,false⟩

/-- The free word retains its own affix. Only the compound consults the
internal retention rules. Both plans must name these very occurrences. -/
structure Cut where
  parent : Parent
  joined : Bool
  ending : Option String
  deriving DecidableEq

def cuts (x : Input) : List (Unit × Cut) :=
  if frame x then
    let g := query x
    let ps := GenitiveJoin.plans g
    (if ps.contains (GenitiveJoin.phrase g) then
      [((),⟨x.parent,false,some (B063.sup .gen x.number)⟩)] else []) ++
    (if ps.contains (GenitiveJoin.joined g) then
      (Retention.choices (site x)).map fun a => ((),⟨x.parent,true,a⟩) else [])
  else []

def legal (c : Cut) := c.ending = some "ṅas" ∨ c.joined = true ∧ c.ending = none

def Forms (x : Input) (c : Cut) := Eligible x ∧ c.parent = x.parent ∧ legal c

theorem plans (x : Input) :
    GenitiveJoin.phrase (query x) ∈ GenitiveJoin.plans (query x) ↔
      CompoundLimits.Source (query x) := by
  simp [GenitiveJoin.free_iff,GenitiveJoin.Forced,query]

theorem compound (x : Input) :
    GenitiveJoin.joined (query x) ∈ GenitiveJoin.plans (query x) ↔
      CompoundLimits.Source (query x) := by
  simp [GenitiveJoin.join_iff,GenitiveJoin.Barred,GenitiveJoin.Withheld,GenitiveJoin.Present,
    GenitiveJoin.Place,CompoundLimits.Restricted,query]

theorem options (x : Input) (h : Eligible x) :
    Retention.choices (site x) = [some "ṅas",none] := by
  have y := h.2.2.2.1
  have n := h.2.2.1
  have both : Retention.Keep (site x) ∧ Retention.Drop (site x) := by
    refine ⟨.inr ⟨?_,.inr rfl,.inr rfl⟩,⟨by simp [site],fun _ => ⟨.inl y,rfl⟩⟩⟩
    exact ⟨x.parent.body.toList,by simp [site,Parent.key]⟩
  rw [(Retention.either _).mpr both]
  simp [Retention.Site.ending,site,n,B063.sup]

def full (p : Parent) : List (Unit × Cut) :=
  [((),⟨p,false,some "ṅas"⟩),((),⟨p,true,some "ṅas"⟩),((),⟨p,true,none⟩)]

-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.Retention | cuts_eq | The original separate plan keeps the inflection and only the joined plan branches at 6.3.24.
theorem cuts_eq (x : Input) :
    cuts x = if Eligible x then full x.parent else [] := by
  by_cases h : Eligible x
  · obtain ⟨a,b⟩ := (domain x).mpr h
    simp [cuts,a,List.contains_iff_mem,plans,compound,b,h,options x h,h.2.2.1,B063.sup,full]
  · rw [if_neg h]
    by_cases a : frame x = true
    · have b : ¬ CompoundLimits.Source (query x) := fun z => h ((domain x).mp ⟨a,z⟩)
      simp [cuts,a,List.contains_iff_mem,plans,compound,b]
    · simp [cuts,a]

theorem cuts_iff (x : Input) (c : Cut) : ((),c) ∈ cuts x ↔ Forms x c := by
  rw [cuts_eq]
  rcases c with ⟨p,j,e⟩
  split
  · next h => cases j <;> simp [full,Forms,h,legal,and_or_left]
  · next h => simp [Forms,h]

def formation : Pass Input Unit Cut where
  accepts := Eligible
  allows x _ c := Forms x c
  run := cuts
  checked := by rintro x ⟨⟩ c; exact cuts_iff x c
  progress := by
    intro x
    exact ⟨fun h => ⟨(),⟨x.parent,false,some "ṅas"⟩,h,rfl,.inl rfl⟩,
      fun ⟨_,_,h⟩ => h.1⟩

/-! The exposed short ṛ meets the a of a surviving ṅas. Both sounds
of the joint substitute are passed to the cluster check with residual s.
A surviving r is distinct from a ru substitute. -/

def merge (a : String) (vowel liquid : Sound) : Sandhi.Nominal :=
  ⟨⟨Sandhi.basic .«ṛ»,Sandhi.basic .a,true,[Sandhi.basic vowel,Sandhi.basic liquid]⟩,
    if a == "ṅas" then .ngas else .other,false⟩

def cluster (vowel liquid : Sound) : FinalConsonants.Proposal FinalConsonants.Cluster B186.Form :=
  ⟨⟨[.basic vowel],.basic liquid,.basic .s,true⟩,[.basic vowel,.basic liquid]⟩

def reduceCase (a : String) : Option (Sound × Sound) :=
  let ur := (Sound.u,Sound.r)
  if VowelJunctions.oblique (merge a ur.1 ur.2) &&
      FinalConsonants.test FinalConsonants.restrictR (cluster ur.1 ur.2)
  then some ur else none

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.FinalConsonants | reduced | The r accompanying u in the joint replacement licenses loss of the residual s.
theorem reduced (a : String) :
    reduceCase a = if a = "ṅas" then some (.u,.r) else none := by
  have dropS := (FinalConsonants.exactAfterR.iff_spec (cluster .u .r)).mpr
    ⟨rfl,rfl,by decide,.inl ⟨rfl,rfl⟩⟩
  by_cases h : a = "ṅas" <;>
    simp [reduceCase,dropS,VowelJunctions.exactOblique.iff_spec,VowelJunctions.Oblique,merge,h]

inductive Edge where
  | bare | breath | dental
  deriving DecidableEq

def Edge.sound : Edge → Retroflexion.Letter
  | .bare => Retroflexion.lit .«ṛ»
  | .breath => .visarga
  | .dental => Retroflexion.lit .s

def beforeS (p : Parent) (vowel liquid : Sound) : Pause.VisargaQuery :=
  let body := (p.body ++ iast vowel).toList
  ⟨body,if liquid == .r then .r else .l,.across .s,body ++ ['ḥ']⟩

def hissing (e : Edge) : Sibilants.Contact :=
  let out := match e with
    | .bare => Sibilants.lit .«ṛ»
    | .breath => .visarga
    | .dental => Sibilants.lit .s
  {Sibilants.propose .visarga (Sibilants.lit .s) out with after := some (Sibilants.lit .v)}

/-- Keep the historical key separate from the sound actually heard. -/
def release (p : Parent) (vowel liquid : Sound) : List (String × Edge) :=
  if Pause.visargaRun (beforeS p vowel liquid) then
    ([Edge.breath,.dental].filter fun e => Sibilants.hiss (hissing e)).map
      fun e => (p.body ++ iast vowel ++ iast liquid,e)
  else []

-- connects: Panini.Certified.Pause | Panini.Certified.Sibilants | released | The r of the surviving first member becomes visarga before s and then admits both 8.3.36 reflexes.
theorem released (p : Parent) : release p .u .r =
    [(p.body ++ "ur",.breath),(p.body ++ "ur",.dental)] := by
  have h := (Pause.exactVisarga.iff_spec (beforeS p .u .r)).mpr
    ⟨.inl rfl,.inr (.inl ⟨.s,rfl,.inr (.inr (.inr rfl))⟩),rfl⟩
  have b := (Sibilants.exactHiss.iff_spec (hissing .breath)).mpr
    ⟨⟨rfl,rfl,rfl⟩,⟨.s,rfl,by decide⟩,.inl rfl⟩
  have s := (Sibilants.exactHiss.iff_spec (hissing .dental)).mpr
    ⟨⟨rfl,rfl,rfl⟩,⟨.s,rfl,by decide⟩,.inr rfl⟩
  simp only [release,h,if_true,List.filter_cons,b,s,List.filter_nil,List.map_cons,List.map_nil]
  cases p <;> rfl

def boundaries (c : Cut) : List (String × Edge) :=
  match c.ending with
  | none => if c.joined then [(c.parent.key,.bare)] else []
  | some a => (reduceCase a).toList.flatMap fun ur => release c.parent ur.1 ur.2

def identity (p : Parent) : Edge → String
  | .bare => p.key
  | _ => p.body ++ "ur"

def Boundary (c : Cut) (e : Edge) :=
  (c.ending = none ∧ c.joined = true ∧ e = .bare) ∨
  (c.ending = some "ṅas" ∧ (e = .breath ∨ e = .dental))

theorem boundary_iff (c : Cut) (k : String) (e : Edge) :
    (k,e) ∈ boundaries c ↔ Boundary c e ∧ k = identity c.parent e := by
  rcases c with ⟨p,j,_|a⟩
  · cases j <;> cases e <;> simp [boundaries,Boundary,identity]
  · by_cases h : a = "ṅas" <;> cases e <;>
      simp [boundaries,reduced,h,released,Boundary,identity]

/-! Include the *second* s of svasā in the tested window. Even when an
s from the first member also survives, only the right onset is tested
by 8.3.84–85. The neighbouring left s can subsequently change under
8.4.41. -/

def onset (sharp : Bool) : Sound := if sharp then .«ṣ» else .s

def window (joined : Bool) (k : String) (e : Edge) (b : Bool) : Retroflexion.Pair :=
  let tail := [Retroflexion.lit .v,Retroflexion.lit .a,Retroflexion.lit .s,
    Retroflexion.Letter.simple .aa]
  {first := k,second := "svasṛ",compound := joined,lastOfFirst := e.sound,
   site := {before := [e.sound],after := tail,
            out := e.sound :: Retroflexion.lit (onset b) :: tail}}

def permit (j : Bool) (k : String) (e : Edge) (b : Bool) :=
  let q := window j k e b
  Retroflexion.aunt q || Retroflexion.genitiveAunt q || (!j && !b)

def Onset (j : Bool) (e : Edge) (b : Bool) :=
  (j = true → e = .bare → b = true) ∧ (b = true → j = true)

theorem permit_iff (p : Parent) (j : Bool) (e : Edge) (b : Bool) :
    permit j (identity p e) e b = true ↔ Onset j e b := by
  simp only [permit,Bool.or_eq_true,Retroflexion.exactAunt.iff_spec,
    Retroflexion.exactGenitiveAunt.iff_spec,Retroflexion.AuntSpec,Retroflexion.GenitiveAuntSpec,
    Retroflexion.Input,Retroflexion.Joined,Retroflexion.Adjacent,Retroflexion.Both,
    Retroflexion.Result,window,Onset]
  cases p <;> cases j <;> cases e <;> cases b <;> decide

def assimilate (b : Bool) :=
  Consonants.runRetro ⟨.s,onset b,false,.pada .other,false,.«ṣ»⟩

theorem assimilation (b : Bool) : assimilate b = b := by
  cases b
  · apply Bool.eq_false_iff.mpr
    intro h
    have bad := ((Consonants.exactRetroflex.iff_spec _).mp h).2.1
    simp [onset] at bad
  · apply (Consonants.exactRetroflex.iff_spec _).mpr
    refine ⟨by decide,by decide,?_,by unfold Consonants.matchesRow; decide⟩
    rintro (⟨_,_,h,_⟩ | ⟨_,_,_,h⟩)
    · cases h
    · simp at h

structure Output where
  joined : Bool
  left : String
  right : String
  deriving DecidableEq

def render (c : Cut) (e : Edge) (b : Bool) : Output :=
  let part := match e with
    | .bare => "ṛ"
    | .breath => "uḥ"
    | .dental => "u" ++ iast (if assimilate b then .«ṣ» else .s)
  ⟨c.joined,c.parent.body ++ part,iast (onset b) ++ "vasā"⟩

/-- Observable constraints, given independently of any local proposals. -/
def spelling (p : Parent) (j : Bool) (e : Edge) (b : Bool) : Output :=
  let last := match e with
    | .bare => "ṛ"
    | .breath => "uḥ"
    | .dental => if b then "uṣ" else "us"
  ⟨j,p.body ++ last,if b then "ṣvasā" else "svasā"⟩

theorem rendered (c : Cut) (e : Edge) (b : Bool) :
    render c e b = spelling c.parent c.joined e b := by
  simp only [render,assimilation]
  cases e <;> cases b <;> rfl

abbrev Trace := Edge × Bool

def sounds (c : Cut) : List (Trace × Output) :=
  (boundaries c).flatMap fun (k,e) =>
    ([false,true].filter (permit c.joined k e)).map fun b => ((e,b),render c e b)

def Sounds (c : Cut) (t : Trace) (o : Output) :=
  Boundary c t.1 ∧ Onset c.joined t.1 t.2 ∧ o = spelling c.parent c.joined t.1 t.2

-- connects: Panini.Certified.Retroflexion | Panini.Certified.Consonants | sounds_iff | The chosen onset of svasā controls subsequent assimilation of a preceding s created from visarga.
theorem sounds_iff (c : Cut) (t : Trace) (o : Output) :
    (t,o) ∈ sounds c ↔ Sounds c t o := by
  rcases t with ⟨e,b⟩
  simp only [sounds,List.mem_flatMap,Prod.exists,List.mem_map,List.mem_filter,
    Prod.mk.injEq,boundary_iff,rendered,Sounds]
  constructor
  · rintro ⟨k,d,⟨h,rfl⟩,a,⟨_,yes⟩,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,(permit_iff ..).mp yes,rfl⟩
  · rintro ⟨h,yes,rfl⟩
    exact ⟨_,e,⟨h,rfl⟩,b,⟨by cases b <;> simp,(permit_iff ..).mpr yes⟩,⟨rfl,rfl⟩,rfl⟩

def pronunciation : Pass Cut Trace Output where
  accepts := legal
  allows := Sounds
  run := sounds
  checked := sounds_iff
  progress := by
    intro c
    constructor
    · rintro (h | ⟨j,h⟩)
      · exact ⟨(.breath,false),_,.inr ⟨h,.inl rfl⟩,by simp [Onset],rfl⟩
      · exact ⟨(.bare,true),_,.inl ⟨h,j,rfl⟩,by simp [Onset,j],rfl⟩
    · rintro ⟨_,_,(⟨h,j,_⟩ | ⟨h,_⟩),_⟩
      · exact .inr ⟨j,h⟩
      · exact .inl h

theorem feeds : formation.Feeds pronunciation := fun _ _ _ h => h.2.2

def grammar := formation.chain pronunciation feeds

/-- A reading names just the construction, the contact and the observable
words. Neither affix choices nor a derivation trace are premises. -/
def Reading (x : Input) (o : Output) :=
  Eligible x ∧ ∃ (j : Bool) (e : Edge) (b : Bool),
    (e = .bare → j = true ∧ b = true) ∧ (b = true → j = true) ∧
    o = spelling x.parent j e b

-- connects: Panini.Whole.Retention | Panini.Certified.Retroflexion | readings_iff | Feed all retained and deleted genitives into the two aunt prescriptions, preserving the free phrase contrast.
theorem readings_iff (x : Input) (o : Output) : o ∈ grammar.outputs x ↔ Reading x o := by
  rw [Pass.realizes]
  change (∃ t : Unit × Cut × Trace, Forms x t.2.1 ∧ Sounds t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨_,c,e,b⟩,⟨h,hp,_⟩,edge,⟨bare,sharp⟩,word⟩
    refine ⟨h,c.joined,e,b,?_,sharp,by rw [← hp]; exact word⟩
    intro eb
    rcases edge with ⟨_,j,_⟩ | ⟨_,u|u⟩
    · exact ⟨j,bare j eb⟩
    · exact absurd (eb.symm.trans u) (by decide)
    · exact absurd (eb.symm.trans u) (by decide)
  · rintro ⟨h,j,e,b,bare,sharp,word⟩
    by_cases he : e = .bare
    · obtain ⟨hj,hb⟩ := bare he
      exact ⟨((),⟨x.parent,j,none⟩,e,b),⟨h,rfl,.inr ⟨hj,rfl⟩⟩,
        .inl ⟨rfl,hj,he⟩,⟨fun _ _ => hb,sharp⟩,word⟩
    · have other : e = .breath ∨ e = .dental := by cases e <;> simp_all
      exact ⟨((),⟨x.parent,j,some "ṅas"⟩,e,b),⟨h,rfl,.inl rfl⟩,
        .inr ⟨rfl,other⟩,⟨fun _ z => (he z).elim,sharp⟩,word⟩

/-- Every licensed cut continues, including each of the two compound
branches, even when one and the same spelling could hide a word edge. -/
theorem continues (x : Input) (c : Cut) (h : ((),c) ∈ cuts x) :
    ∃ t o, (((),c,t),o) ∈ grammar.run x :=
  formation.continues pronunciation feeds h

theorem progress (x : Input) : Eligible x ↔ ∃ o, o ∈ grammar.outputs x := by
  constructor
  · intro h
    exact ⟨_,(readings_iff _ _).mpr
      ⟨h,true,.bare,true,fun _ => ⟨rfl,rfl⟩,fun _ => rfl,rfl⟩⟩
  · rintro ⟨o,m⟩
    exact ((readings_iff x o).mp m).1

/-- Two finite passes. The first tests two plans. The second considers
at most two reflexes of a given edge and two onset candidates per reflex.
Only the lexical and dependency lists require input-dependent scans. -/
def inventory (p : Parent) : List Output :=
  [⟨false,p.body ++ "uḥ","svasā"⟩,⟨false,p.body ++ "us","svasā"⟩,
   ⟨true,p.body ++ "uḥ","svasā"⟩,⟨true,p.body ++ "uḥ","ṣvasā"⟩,
   ⟨true,p.body ++ "us","svasā"⟩,⟨true,p.body ++ "uṣ","ṣvasā"⟩,
   ⟨true,p.body ++ "ṛ","ṣvasā"⟩]

theorem inventory_eq (x : Input) :
    grammar.outputs x = if Eligible x then inventory x.parent else [] := by
  rw [grammar,Pass.outputs_chain]
  change ((cuts x).map Prod.snd).flatMap pronunciation.outputs = _
  rw [cuts_eq]
  split
  · cases x.parent <;> rfl
  · rfl

theorem bound (x : Input) :
    (grammar.run x).length ≤ 7 ∧ (grammar.outputs x).Nodup := by
  have count : (grammar.outputs x).length = (grammar.run x).length := List.length_map Prod.snd
  rw [← count,inventory_eq]
  split
  · cases x.parent <;> decide
  · simp

theorem second_dental (x : Input) {o : Output} (h : o ∈ grammar.outputs x) :
    o.right = "svasā" ∨ o.right = "ṣvasā" := by
  obtain ⟨_,_,_,b,_,_,rfl⟩ := (readings_iff _ _).mp h
  cases b <;> simp [spelling]

def exampleOf (p : Parent) : Input :=
  {parent := p,dependent := 2,head := 7,links := [(7,2)],kin := [2,7]}

theorem witnesses :
    ⟨true,"mātṛ","ṣvasā"⟩ ∈ grammar.outputs (exampleOf .mother) ∧
    ⟨true,"mātuḥ","svasā"⟩ ∈ grammar.outputs (exampleOf .mother) ∧
    ⟨true,"pituḥ","ṣvasā"⟩ ∈ grammar.outputs (exampleOf .father) ∧
    ⟨true,"pituṣ","ṣvasā"⟩ ∈ grammar.outputs (exampleOf .father) ∧
    ⟨false,"pitus","svasā"⟩ ∈ grammar.outputs (exampleOf .father) := by decide

theorem controls :
    ⟨true,"mātṛ","svasā"⟩ ∉ grammar.outputs (exampleOf .mother) ∧
    ⟨false,"mātuḥ","ṣvasā"⟩ ∉ grammar.outputs (exampleOf .mother) ∧
    ⟨true,"pitus","ṣvasā"⟩ ∉ grammar.outputs (exampleOf .father) ∧
    ⟨true,"pituṣ","ṣvaṣā"⟩ ∉ grammar.outputs (exampleOf .father) ∧
    grammar.outputs {exampleOf .mother with kin := [7]} = [] ∧
    grammar.outputs {exampleOf .father with links := [(2,3)]} = [] ∧
    grammar.outputs {exampleOf .father with left := some .abl} = [] ∧
    grammar.outputs {exampleOf .mother with sister := "pati"} = [] := by decide

end Panini.Whole.WordRetro
