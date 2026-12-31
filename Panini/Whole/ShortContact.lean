import Panini.Whole.Pass
import Panini.Whole.BhujSuffix
import Panini.Whole.BirthPlace
import Panini.Certified.Tense
import Panini.Certified.StemChanges
import Panini.Certified.EchoVowels
import Panini.Certified.ConsonantChoice

/-!
# Short i, long ī and the dental cluster in past niṣṭhā stems

This is the direct-contact branch for the two prospective past suffixes.
The input identifies the simple lexical root after its earlier changes
to final ā. It also records the vow reading, any intervening material
and all temporal alternatives. The two proposals are before role selection.
We assume no additional loss of marker status, preverb affecting dā,
intensive, Vedic stipulation or further competing stem rule. An intervening
augment closes this branch. Its distribution is an upstream question.
The output is the unaccented radical plus suffix, excluding earlier members,
their junctions and nominal inflection. In particular the forms for śā and
chā display only the right-hand part of the examples in the Kāśikā.

The Nyāsa at 7.4.40 puts short i ahead of the dental substitute for do
(dyati) and ahead of general ī elsewhere. At 41 the vow reading blocks
retention on śā alone. At 42 only dadhāti gets hi. At 46 follow the
th-final analysis, before the car operation. Dāp and daip lack ghu.
The special preverb environment of 47 and ktvā of 43–44 are outside.
Sources, Kāśikā and Nyāsa with Bālamanoramā on the competing changes
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Whole.ShortContact

open Certified Derivation
open Batch.B008 (Phone oral)
open EchoVowels (TSite)

inductive Root where
  | dyati | syati | ma | mang | meng | stand | sha | cha
  | place | dhet | give | dap | daip
  deriving DecidableEq

inductive Ending where
  | kta | ktavatu
  deriving DecidableEq

structure Input where
  root : Root
  time : Tense.Calendar
  vow : Bool := false
  gap : List Phone := []

structure Joint where
  root : Root
  vow : Bool
  ending : Ending

def Eligible (x : Input) := Tense.Past x.time ∧ x.gap = []

def license (x : Input) (e : Ending) :=
  let sign : Tense.Sign := if e = .kta then .kta else .ktavatu
  let label : Labels.Affix := if e = .kta then .kta else .ktavatu
  Tense.nistha {time := x.time, result := .give sign} &&
    PronounScope.tagged .nistha label && x.gap.isEmpty

theorem license_iff (x : Input) (e : Ending) : license x e = true ↔ Eligible x := by
  cases e <;> simp [license,Tense.exactNistha.iff_spec,Tense.NisthaLaw,
    PronounScope.exactNistha.iff_spec,PronounScope.nisthaPair,Eligible]

def attach (x : Input) (e : Ending) : Joint := ⟨x.root,x.vow,e⟩

def select : Pass Input Ending Joint where
  accepts := Eligible
  allows x e j := Eligible x ∧ j = attach x e
  run x := ([Ending.kta,.ktavatu].filter (license x)).map fun e => (e,attach x e)
  checked := by
    intro x e j
    rw [List.mem_map]
    constructor
    · rintro ⟨a,h,m⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
      exact ⟨(license_iff x a).mp (List.mem_filter.mp h).2,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨e,List.mem_filter.mpr ⟨by cases e <;> simp,(license_iff x e).mpr h⟩,rfl⟩
  progress x := ⟨fun h => ⟨.kta,_,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-! The same marker log supplies both the hidden k and the pronounced
phones. The u of ktavatu protects the preceding t while still present. -/

def teaching : Ending → List Phone
  | .kta => [Bhuj.ka,Eti.t,oral .a]
  | .ktavatu => [Bhuj.ka,Eti.t,oral .a,.c .v,oral .a,Eti.t,Bhuj.nasalU]

def log (e : Ending) := Markers.parse (.affix false false) (teaching e)
def tags (e : Ending) := (log e).filterMap Bhuj.key
def body (e : Ending) := Markers.audible (log e)
def text (e : Ending) := Markers.spell (body e)
def atoms (e : Ending) := (body e).map (fun p => Markers.spell [p])

def blocks : Ending → List ItMarkers.Block
  | .kta => [.it Bhuj.ka [],.sound Eti.t,.sound (oral .a)]
  | .ktavatu => [.it Bhuj.ka [],.sound Eti.t,.sound (oral .a),.sound (.c .v),
      .sound (oral .a),.sound Eti.t,.it Bhuj.nasalU []]

def spot (e : Ending) (n : Nat) (p : Phone) : ItMarkers.Site :=
  {domain := .affix false false,text := teaching e,pos := n,span := [p]}

def designation (e : Ending) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := tags e,out := [.ardhadhatuka]}

def Parsed (e : Ending) :=
  ItMarkers.startSpec ItMarkers.lashakuSpec (spot e 0 Bhuj.ka) ∧
  (e = .ktavatu → ItMarkers.nasalSpec (spot e 6 Bhuj.nasalU)) ∧
  Markers.source (log e) = teaching e ∧ ItMarkers.deletionSpec ⟨blocks e,body e⟩ ∧
  Absolutives.RemainderSpec (designation e) ∧
  tags e = (if e = .kta then ['k'] else ['k','u']) ∧
  atoms e = (if e = .kta then ["t","a"] else ["t","a","v","a","t"]) ∧
  text e = (if e = .kta then "ta" else "tavat")

theorem parsed (e : Ending) : Parsed e := by
  refine ⟨(ItMarkers.exactLashaku.iff_spec _).mp ?_,?_,?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,
    (Absolutives.exactRemainder.iff_spec _).mp ?_,?_,?_,?_⟩
  · cases e <;> rfl
  · rintro rfl
    exact (ItMarkers.exactNasal.iff_spec _).mp rfl
  all_goals cases e <;> rfl

def Root.left : Root → String
  | .dyati | .give | .dap | .daip => "d"
  | .place | .dhet => "dh"
  | .syati => "s"
  | .stand => "sth"
  | .ma | .mang | .meng => "m"
  | .sha => "ś"
  | .cha => "ch"

def Root.slp : Root → List Char
  | .place | .dhet => ['D']
  | .stand => ['s','T']
  | .sha => ['S']
  | .cha => ['C']
  | r => r.left.toList

def Root.identity : Root → Labels.Root
  | .dyati => .«do»
  | .give => .«ḍudāñ»
  | .place => .«ḍudhāñ»
  | .dhet => .«dheṭ»
  | .dap => .«dāp»
  | .daip => .daip
  | _ => .other

def Root.radical : Root → EchoVowels.Radical
  | .dyati => .dyati | .syati => .syati
  | .ma => .ma | .mang => .mang | .meng => .meng
  | .stand => .stand | .sha => .sha | .cha => .cha
  | .place => .place | .give => .give
  | _ => .other

def Root.entry : Root → StemChanges.LongEntry
  | .ma => .ma | .mang => .mang | .meng => .meng
  | .stand => .stha | .syati => .soEnd
  | _ => .other

def site (j : Joint) : TSite :=
  {root := j.root.radical,onset := j.root.left,vow := j.vow,
   right := .other (atoms j.ending) ((tags j.ending).contains 'k')}

def dental (j : Joint) : EchoVowels.WithLeft :=
  ⟨site j,Labels.ghu j.root.identity,.absent⟩

def longSite (j : Joint) : StemChanges.LongSite :=
  {left := j.root.slp,last := 'A',entry := j.root.entry,
   ghu := Labels.ghu j.root.identity,out := j.root.slp ++ ['I'],
   following :=
     {tag := if j.ending = .kta then .kta else .ktavatu
      sounds := (text j.ending).toList
      marks := tags j.ending
      secondary := Absolutives.assigns (designation j.ending) .ardhadhatuka}}

theorem contact (j : Joint) : EchoVowels.Takit (site j) := by
  obtain ⟨_,_,_,_,_,k,a,_⟩ := parsed j.ending
  simp only [EchoVowels.Takit,site,k,a]
  split <;> simp

theorem ghu (r : Root) : Labels.ghu r.identity = true ↔
    r = .give ∨ r = .dyati ∨ r = .place ∨ r = .dhet := by
  rw [PronounScope.exactGhu.iff_spec]
  cases r <;> simp [Root.identity,PronounScope.ghuRoots]

def special (j : Joint) :=
  EchoVowels.obligatory (site j) ++ EchoVowels.options (site j) ++
    EchoVowels.placeHi (site j)

def Special (r : Root) (v : Bool) (s : String) : Prop :=
  match r with
  | .dyati => s = "di"
  | .syati => s = "si"
  | .ma | .mang | .meng => s = "mi"
  | .stand => s = "sthi"
  | .sha => s = "śi" ∨ (v = false ∧ s = "śā")
  | .cha => s = "chi" ∨ s = "chā"
  | .place => s = "hi"
  | _ => False

-- connects: Panini.Certified.ItMarkers | Panini.Certified.EchoVowels | special_iff | The erased initial k is still operative before the t exposed by its deletion.
theorem special_iff (j : Joint) (s : String) :
    s ∈ special j ↔ Special j.root j.vow s := by
  have a := (CompoundGender.check_iff EchoVowels.obligatory ⟨site j,s⟩).symm.trans
    (EchoVowels.exactShortI.iff_spec _)
  have b := (CompoundGender.check_iff EchoVowels.options ⟨site j,s⟩).symm.trans
    (EchoVowels.exactVow.iff_spec _)
  have c := (CompoundGender.check_iff EchoVowels.placeHi ⟨site j,s⟩).symm.trans
    (EchoVowels.exactPlace.iff_spec _)
  simp only [special,List.mem_append,a,b,c,EchoVowels.Obligatory,EchoVowels.Options,
    contact,true_and]
  cases h : j.root <;> simp [site,h,Root.left,Root.radical,Special]

-- connects: Panini.Certified.PronounScope | Panini.Certified.EchoVowels | dental_iff | Ghu and the actual root onset jointly admit two dā readings before the dyati override.
theorem dental_iff (j : Joint) (s : String) :
    s ∈ EchoVowels.basicDa (dental j) ↔
      (j.root = .give ∨ j.root = .dyati) ∧ s = "dath" := by
  have h := (CompoundGender.check_iff EchoVowels.basicDa ⟨dental j,s⟩).symm.trans
    (EchoVowels.exactDa.iff_spec _)
  rw [h]
  simp only [EchoVowels.DaSite,dental,ghu,contact,and_true]
  cases k : j.root <;> simp [site,k,Root.left]

theorem long_iff (j : Joint) : StemChanges.ghuI (longSite j) = true ↔
    j.root ≠ .dap ∧ j.root ≠ .daip ∧ j.root ≠ .sha ∧ j.root ≠ .cha := by
  have dom : StemChanges.LongDomain (longSite j) := by
    obtain ⟨_,_,_,_,d,k,_,t⟩ := parsed j.ending
    refine ⟨rfl,(Absolutives.exactRemainder.iff_spec _).mpr d,?_,?_⟩
    · simp only [StemChanges.Marked,longSite,k]
      split <;> simp
    · simp only [StemChanges.Begins,longSite,t]
      split
      · exact ⟨'t',['a'],rfl,.inl (.inl (by decide))⟩
      · exact ⟨'t',['a','v','a','t'],rfl,.inl (.inl (by decide))⟩
  rw [StemChanges.exactGhuI.iff_spec,StemChanges.GhuI,and_iff_right dom]
  simp only [StemChanges.Group,longSite,ghu,and_true]
  cases j.root <;> simp [Root.entry]

/-! Resolve the three levels on the original site. The two alternatives
in the optional rule belong to one level, so neither can be lost merely
because another alternative on that level was successful. -/

def defaultForm (j : Joint) :=
  j.root.left ++ (if StemChanges.ghuI (longSite j) then "ī" else "ā")

def pending (j : Joint) :=
  BirthPlace.prefer (special j)
    (BirthPlace.prefer (EchoVowels.basicDa (dental j)) [defaultForm j])

def Raw (r : Root) (v : Bool) (s : String) :=
  Special r v s ∨ (r = .give ∧ s = "dath") ∨ (r = .dhet ∧ s = "dhī") ∨
    ((r = .dap ∨ r = .daip) ∧ s = "dā")

-- connects: Panini.Certified.StemChanges | Panini.Certified.EchoVowels | priority | Specific i and hi outrank general ī, with a further competition between di and dath.
theorem priority (j : Joint) (s : String) : s ∈ pending j ↔ Raw j.root j.vow s := by
  have low (a : String) : a ∈ [defaultForm j] ↔ a = defaultForm j := by simp
  refine (BirthPlace.prefer_iff (special_iff j)
    (BirthPlace.prefer_iff (dental_iff j) low) s).trans ?_
  simp only [BirthPlace.Wins,defaultForm,long_iff]
  cases j.root <;> simp [Special,Raw,Root.left]

theorem pending_nonempty (j : Joint) : pending j ≠ [] :=
  BirthPlace.productive_prefer _ _ (BirthPlace.productive_prefer _ _ (by simp))

/-! No member of the resolved inventory except dath ends in a stop.
The small projection is total on the checked exponents ta and tavat. -/

def dentalSound : String → Option Sound
  | "a" => some .a
  | "v" => some .v
  | "t" => some .t
  | _ => none

def hardSite (e : Ending) : ConsonantChoice.Contact :=
  {x := .th,right := (atoms e).filterMap dentalSound,padaEnd := false,out := .t}

def harden (e : Ending) (s : String) :=
  if s = "dath" ∧ ConsonantChoice.hardContact (hardSite e) then "dat" else s

theorem harden_eq (e : Ending) (s : String) :
    harden e s = if s = "dath" then "dat" else s := by
  have h : ConsonantChoice.hardContact (hardSite e) = true := by
    apply (ConsonantChoice.exactHard.iff_spec _).mpr
    obtain ⟨_,_,_,_,_,_,a,_⟩ := parsed e
    simp only [ConsonantChoice.HardContactSpec,hardSite,a]
    split
    · exact ⟨⟨.t,[.a],rfl,by decide⟩,by unfold ConsonantChoice.Car; decide⟩
    · exact ⟨⟨.t,[.a,.v,.a,.t],rfl,by decide⟩,by unfold ConsonantChoice.Car; decide⟩
  simp [harden,h]

/-- Independent characterization of the audible portion to the left of
the affix. Neither competing proposals nor unapplied rules occur here. -/
def Shape (r : Root) (v : Bool) (y : String) : Prop :=
  match r with
  | .dyati | .syati | .ma | .mang | .meng | .stand => y = r.left ++ "i"
  | .sha | .cha => y = r.left ++ "i" ∨
      ((r = .cha ∨ v = false) ∧ y = r.left ++ "ā")
  | .place => y = "hi"
  | .dhet => y = "dhī"
  | .give => y = "dat"
  | .dap | .daip => y = "dā"

def stems (j : Joint) := (pending j).map (harden j.ending)

-- connects: Panini.Certified.EchoVowels | Panini.Certified.ConsonantChoice | stems_iff | Only the winning th-final radical feeds car before the audible t. The dyati exception prevents that contact.
theorem stems_iff (j : Joint) (y : String) :
    y ∈ stems j ↔ Shape j.root j.vow y := by
  simp only [stems,List.mem_map,priority,harden_eq]
  cases j.root <;> simp [Raw,Special,Shape,Root.left,or_and_right,and_assoc,
    exists_or,exists_and_left] <;> simp only [eq_comm]

def endingText : Ending → String
  | .kta => "ta"
  | .ktavatu => "tavat"

theorem text_eq (e : Ending) : text e = endingText e := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := parsed e
  rw [h]
  cases e <;> rfl

def result (j : Joint) (s : String) := s ++ text j.ending

def realize : Pass Joint String String where
  accepts _ := True
  allows j s w := Shape j.root j.vow s ∧ w = s ++ endingText j.ending
  run j := (stems j).map fun s => (s,result j s)
  checked := by
    intro j s w
    rw [List.mem_map]
    constructor
    · rintro ⟨a,h,m⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
      exact ⟨(stems_iff j a).mp h,by rw [result,text_eq]⟩
    · rintro ⟨h,rfl⟩
      exact ⟨s,(stems_iff j s).mpr h,by rw [result,text_eq]⟩
  progress := by
    intro j
    obtain ⟨s,h⟩ := List.exists_mem_of_ne_nil _ (pending_nonempty j)
    exact iff_of_true trivial ⟨_,_,(stems_iff j _).mp (List.mem_map_of_mem h),rfl⟩

def grammar := select.chain realize (fun _ _ _ _ => trivial)

def Reading (x : Input) (w : String) :=
  (∀ t ∈ Tense.times x.time, ∃ f, Tense.finish t = some f ∧ f < x.time.now) ∧
  x.gap = [] ∧ ∃ s, Shape x.root x.vow s ∧ (w = s ++ "ta" ∨ w = s ++ "tavat")

-- connects: Panini.Certified.Tense | Panini.Certified.EchoVowels | sound_complete | Both prospective past affixes feed the optional or obligatory root edits on direct contact, with a witness for each observable form.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨e,j,s⟩,⟨⟨past,clear⟩,hj⟩,shape,hw⟩
    change j = attach x e at hj
    subst j
    refine ⟨past,clear,s,shape,?_⟩
    cases e
    · exact .inl hw
    · exact .inr hw
  · rintro ⟨past,clear,s,shape,h|h⟩
    · exact ⟨(.kta,attach x .kta,s),⟨⟨past,clear⟩,rfl⟩,shape,h⟩
    · exact ⟨(.ktavatu,attach x .ktavatu,s),⟨⟨past,clear⟩,rfl⟩,shape,h⟩

/-- A single selected radical even witnesses progress for both suffixes. -/
theorem progress (x : Input) : Eligible x ↔ ∃ s,
    s ++ "ta" ∈ grammar.outputs x ∧ s ++ "tavat" ∈ grammar.outputs x := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨s,_,shape,_⟩ := (realize.progress (attach x .kta)).mp trivial
    exact ⟨s,(sound_complete _ _).mpr ⟨a,b,s,shape,.inl rfl⟩,
      (sound_complete _ _).mpr ⟨a,b,s,shape,.inr rfl⟩⟩
  · rintro ⟨_,h,_⟩
    obtain ⟨a,b,_⟩ := (sound_complete _ _).mp h
    exact ⟨a,b⟩

/-- The calendar and contact checks are finite list scans. Two candidates
each have one acyclic resolution and at most two branches. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 4 := by
  have localBound (j : Joint) : (realize.outputs j).length ≤ 2 := by
    simp only [Pass.outputs,realize,List.length_map,stems]
    rcases j with ⟨r,v,e⟩
    cases r <;> cases v <;> cases e <;> decide
  have first : select.outputs x =
      if license x .kta then [attach x .kta,attach x .ktavatu] else [] := by
    have same : license x .ktavatu = license x .kta := by
      exact Bool.eq_iff_iff.mpr ((license_iff x _).trans (license_iff x _).symm)
    cases h : license x .kta <;> simp [Pass.outputs,select,same,h]
  rw [grammar,Pass.outputs_chain,first]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
    exact Nat.add_le_add (localBound _) (localBound _)
  · decide

private def past (r : Root) : Input :=
  {root := r,time := ⟨20,12,7,⟨6,some 3⟩,[⟨13,some 5⟩]⟩}

theorem competing :
    grammar.outputs (past .dyati) = ["dita","ditavat"] ∧
    grammar.outputs (past .give) = ["datta","dattavat"] ∧
    grammar.outputs (past .dap) = ["dāta","dātavat"] ∧
    grammar.outputs (past .place) = ["hita","hitavat"] ∧
    grammar.outputs (past .dhet) = ["dhīta","dhītavat"] ∧
    grammar.outputs (past .stand) = ["sthita","sthitavat"] := by decide

theorem options :
    grammar.outputs (past .sha) = ["śita","śāta","śitavat","śātavat"] ∧
    grammar.outputs {past .sha with vow := true} = ["śita","śitavat"] ∧
    grammar.outputs {past .cha with vow := true} = ["chita","chāta","chitavat","chātavat"] :=
  by decide

theorem reject :
    grammar.outputs {past .give with gap := [oral .i]} = [] ∧
    grammar.outputs {past .give with time :=
      ⟨20,12,7,⟨6,some 3⟩,[⟨13,some 7⟩]⟩} = [] ∧
    "datta" ∉ grammar.outputs (past .dyati) ∧
    "dathta" ∉ grammar.outputs (past .give) ∧
    "śāta" ∉ grammar.outputs {past .sha with vow := true} ∧
    "dhīta" ∉ grammar.outputs (past .place) := by decide

end Panini.Whole.ShortContact
