import Panini.Certified.FirstMembers
import Panini.Certified.Sandhi
import Panini.Certified.SibilantLimits

/-!
# From exposed edges in 6.3 to a joined sound window

Use the lexical keys, suffix identities and readings of
Certified.FirstMembers. The actual phone spans are distinct from
those keys. In particular the initial sound tested in 124 is read
from the right span. Accent is projected away, including the acute
in the key sadhrí. We assume an analyzed, immediate contact, before
any further inflection. Only the joined branch is sought.

The first pass collects local first-member substitutions, the two
outcomes for anya before artha, and supported lengthenings in
115–120, 124–126, 128–132, 135 and 139. The right-hand day change
in 110 is on ahna itself before locative ṅi. Edits on opposite
sides combine, edits on the same span are proposals before other
arbitration. No result means no edit here or no covered contact.
For a followed vowel the contact pass covers a or ā meeting a, and
ik meeting a. At a consonant contact it simply rejoins, leaving
voicing, palatalization, etc. to later passes. This does not settle
special hiatus, internal changes elsewhere in a span, the later
a-loss in ahan, or competing prescriptions outside the fragment.

The last section treats a different source of an exposed vowel,
internal ḍh loss, following the ordinary and nigama contrasts of
Batch.B149. All examples are tests of the stated windows.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
-/

namespace Panini.Whole.LeftContact

open Certified FirstMembers
open Batch.B126 (Phone)

abbrev Span := List Phone
abbrev Edge := Span × Phone

structure Input where
  base : Focus
  right : Span
  kind : Kind := .tatpurusa
  outer : String := ""
  students : Bool := false
  pronoun : Bool := false
  numeral : Bool := false
  silent : Bool := false
  relation : Batch.B149.Role := .other

def focus (x : Input) : Focus := {x.base with initial := x.right.head?}

def site (x : Input) : Site :=
  match x.base.following with
  | .member _ => .member x.kind
  | .suffix k => .affix k
  | _ => .outside

def frame (x : Input) : Frame :=
  {left := x.base.key, site := site x, outer := x.outer,
   right := match x.base.following with | .member k => k | _ => "",
   commonStudy := x.students, suffix := x.base.derivedWith, lostA := x.base.lostA,
   intrinsicallyZero := x.silent, vedic := x.base.register != .ordinary,
   onset := x.right.head?}

def offer {α : Type} (b : Bool) (z : α) := if b then [z] else []

theorem offered {α : Type} (b : Bool) (z t : α) : t ∈ offer b z ↔ b = true ∧ t = z := by
  simp [offer,List.mem_ite_nil_right]

/-! ## Replacements. The last sound remains exposed for the next pass. -/

def sa : Edge := ([.p .s],.p .a)
def longI : Edge := ([],.ii)
def ki : Edge := ([.p .k],.ii)
def tiri : Edge := ([.p .t,.p .i,.p .r],.p .i)
def sadhri : Edge := ([.p .s,.p .a,.p .dh,.p .r],.p .i)
def sadha : Edge := ([.p .s,.p .a,.p .dh],.p .a)
def anya : Edge := ([.p .a,.p .n,.p .y],.p .a)
def anyad : Edge := ([.p .a,.p .n,.p .y,.p .a],.p .d)

def shorten (f : Frame) :=
  form "samāna" twelve "sa" false ⟨f,"sa"⟩ ||
  form "samāna" students "sa" false ⟨f,"sa"⟩ ||
  form "samāna" likeness "sa" false ⟨f,"sa"⟩

def pronoun (x : Input) : Pronoun :=
  ⟨frame x,x.pronoun,x.base.front ++ [x.base.last],x.base.front ++ [.aa]⟩

def replacements (x : Input) :=
  let f := frame x
  offer (shorten f) sa ++
  offer (interrogatives ⟨f,"ī"⟩) longI ++
  offer (interrogatives ⟨f,"kī"⟩) ki ++
  offer (pronounA (pronoun x)) (x.base.front,Phone.aa) ++
  offer (form "tiras" withA "tiri" false ⟨f,"tiri"⟩) tiri ++
  offer (form "saha" direction "sadhrí" false ⟨f,"sadhrí"⟩) sadhri ++
  offer (form "saha" sadh "sadha" false ⟨f,"sadha"⟩) sadha ++
  offer (augment ⟨f,x.relation,"anyad"⟩ || purpose ⟨f,x.relation,"anyad"⟩) anyad ++
  offer (purpose ⟨f,x.relation,"anya"⟩) anya

def Replace (x : Input) (l : Edge) :=
  let f := frame x
  ((Twelve ⟨f,"sa"⟩ ∨ Students ⟨f,"sa"⟩ ∨ LikenessChange ⟨f,"sa"⟩) ∧ l = sa) ∨
  ((Extent f ∧ f.left = "idam") ∧ l = longI) ∨
  ((Extent f ∧ f.left = "kim") ∧ l = ki) ∨
  ((x.pronoun = true ∧ f.left ≠ "idam" ∧ f.left ≠ "kim" ∧ Extent f) ∧
    l = (x.base.front,.aa)) ∨
  ((f.left = "tiras" ∧ Direction f ∧ f.lostA = false) ∧ l = tiri) ∨
  ((f.left = "saha" ∧ Direction f) ∧ l = sadhri) ∨
  (VedicSaha ⟨f,"sadha"⟩ ∧ l = sadha) ∨
  ((Augment ⟨f,x.relation,"anyad"⟩ ∨ Purpose ⟨f,x.relation,"anyad"⟩) ∧ l = anyad) ∨
  (Purpose ⟨f,x.relation,"anya"⟩ ∧ l = anya)

private theorem pronoun_iff (x : Input) :
    pronounA (pronoun x) = true ↔ x.pronoun = true ∧ (frame x).left ≠ "idam" ∧
      (frame x).left ≠ "kim" ∧ Extent (frame x) := by
  rw [exactPronounA.iff_spec]
  unfold PronounA
  exact ⟨fun ⟨p,a,b,e,_⟩ => ⟨p,a,b,e⟩,
    fun ⟨p,a,b,e⟩ => ⟨p,a,b,e,x.base.front,x.base.last,rfl,rfl⟩⟩

theorem replacements_iff (x : Input) (l : Edge) :
    l ∈ replacements x ↔ Replace x l := by
  simp [replacements,List.mem_append,offered,shorten,exactTwelve.iff_spec,
    exactStudents.iff_spec,exactLikenessChange.iff_spec,exactPairs.iff_spec,
    pronoun_iff,exactTiri.iff_spec,exactSadhri.iff_spec,exactVedicSaha.iff_spec,
    exactAugment.iff_spec,exactPurpose.iff_spec,Replace,Interrogatives,Takes,Tiri,Sadhri,
    or_assoc]

/-! ## A common long-grade proposal

The predicates inspect the *same* replacement and the same contact.
In particular a naming matup and a mantra matup can coincide.
-/

def stretch (q : Stretch) :=
  lengthen ear q || lengthen seven q || lengthen geographic q ||
  lengthen valac q || lengthen many q || lengthen reeds q ||
  lengthen dental q || lengthen namedEight q || lengthen extendedEight q ||
  lengthen ruleAll q || lengthen nara q || lengthen sage q ||
  lengthen mantraMat q || lengthen herb q || lengthen disyllable q ||
  lengthen replacement q

def Stretching (q : Stretch) :=
  Ear q ∨ Seven q ∨ Geographic q ∨ Valac q ∨ Many q ∨ Reeds q ∨
  Dental q ∨ NamedEight q ∨ ExtendedEight q ∨ RuleAll q ∨ Nara q ∨ Sage q ∨
  MantraMat q ∨ Herb q ∨ Disyllable q ∨ Replacement q

theorem stretch_iff (q : Stretch) : stretch q = true ↔ Stretching q := by
  simp only [stretch,Stretching,Bool.or_eq_true,or_assoc,
    exactEar.iff_spec,exactSeven.iff_spec,exactGeographic.iff_spec,
    exactValac.iff_spec,exactMany.iff_spec,exactReeds.iff_spec,
    exactDental.iff_spec,exactNamedEight.iff_spec,exactExtendedEight.iff_spec,
    exactRuleAll.iff_spec,exactNara.iff_spec,exactSage.iff_spec,
    exactMantraMat.iff_spec,exactHerb.iff_spec,exactDisyllable.iff_spec,
    exactReplacement.iff_spec]

private theorem target {s : Focus} {v : Phone}
    (h : Stretching ⟨s,s.front ++ [v]⟩) : longVowel s.last = some v := by
  have g : Long ⟨s,s.front ++ [v]⟩ := by
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact h.1
  obtain ⟨_,w,e,grade⟩ := g
  have ew : v = w := by simpa using e
  subst w
  change Grade s.last v at grade
  generalize s.last = t at *
  rcases grade with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ |
    ⟨rfl|rfl|rfl,rfl⟩ | ⟨h,rfl⟩ <;> try rfl
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

def grades (s : Focus) :=
  (longVowel s.last).toList.flatMap fun v =>
    offer (stretch ⟨s,s.front ++ [v]⟩) (s.front,v)

theorem grades_iff (s : Focus) (l : Edge) :
    l ∈ grades s ↔ ∃ v, Stretching ⟨s,s.front ++ [v]⟩ ∧ l = (s.front,v) := by
  simp only [grades,List.mem_flatMap,Option.mem_toList,offered,stretch_iff]
  exact ⟨fun ⟨v,_,a⟩ => ⟨v,a⟩,fun ⟨v,h,e⟩ => ⟨v,target h,h,e⟩⟩

/-! ## Editing both sides

The unchanged side is carried through only when it has no proposal.
There is no implicit identity derivation when both sets are empty.
-/

def ahna : Span := [.p .a,.p .h,.p .n,.p .a]
def ahan : Span := [.p .a,.p .h,.p .a,.p .n]

def days (x : Input) :=
  if x.right = ahna then
    offer (day ⟨frame x,x.numeral,"ahan"⟩) ahan ++
    offer (day ⟨frame x,x.numeral,"ahna"⟩) ahna
  else []

def DayHead (x : Input) (r : Span) :=
  x.right = ahna ∧ Inside (frame x).site ∧ (frame x).right = "ahna" ∧
  (frame x).outer = "ṅi" ∧
  (x.numeral = true ∨ (frame x).left = "vi" ∨ (frame x).left = "sāya") ∧
  (r = ahan ∨ r = ahna)

theorem days_iff (x : Input) (r : Span) : r ∈ days x ↔ DayHead x r := by
  simp [days,List.mem_ite_nil_right,offered,exactDay.iff_spec,DaySpec,DayHead,
    and_or_left,or_and_right,and_assoc,or_assoc]

def lefts (x : Input) := replacements x ++ grades (focus x)

def Edited (x : Input) (l : Edge) :=
  Replace x l ∨ ∃ v, Stretching ⟨focus x,x.base.front ++ [v]⟩ ∧ l = (x.base.front,v)

theorem lefts_iff (x : Input) (l : Edge) : l ∈ lefts x ↔ Edited x l := by
  rw [lefts,List.mem_append,replacements_iff,grades_iff]
  rfl

def carry {α : Type} (old : α) (xs : List α) := if xs.isEmpty then [old] else xs

def Choice {α : Type} (p : α → Prop) (old z : α) := p z ∨ (¬ (∃ t, p t) ∧ z = old)

private theorem empty_iff {α : Type} {xs : List α} {p : α → Prop}
    (h : ∀ a, a ∈ xs ↔ p a) : xs.isEmpty = true ↔ ¬ ∃ t, p t := by
  simp only [← h]
  cases xs <;> simp

private theorem carry_iff {α : Type} {xs : List α} {p : α → Prop}
    (h : ∀ a, a ∈ xs ↔ p a) (old z : α) :
    z ∈ carry old xs ↔ Choice p old z := by
  by_cases b : ∃ t, p t
  · simp [carry,empty_iff h,b,h,Choice]
  · have e : ¬ p z := fun g => b ⟨z,g⟩
    simp [carry,empty_iff h,b,e,Choice]

def original (x : Input) : Edge := (x.base.front,x.base.last)

def pairs (x : Input) :=
  if x.base.connected && !((lefts x).isEmpty && (days x).isEmpty) then
    (carry (original x) (lefts x)).flatMap fun l => (carry x.right (days x)).map (l,·)
  else []

def Pairing (x : Input) (l : Edge) (r : Span) :=
  x.base.connected = true ∧
  ((∃ t, Edited x t) ∨ (∃ t, DayHead x t)) ∧
  Choice (Edited x) (original x) l ∧ Choice (DayHead x) x.right r

theorem pairs_iff (x : Input) (l : Edge) (r : Span) :
    (l,r) ∈ pairs x ↔ Pairing x l r := by
  have both : (!((lefts x).isEmpty && (days x).isEmpty)) = true ↔
      ((∃ t, Edited x t) ∨ (∃ t, DayHead x t)) := by
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,
      empty_iff (lefts_iff x),empty_iff (days_iff x)]
    rw [← not_or, Classical.not_not]
  rw [pairs,List.mem_ite_nil_right,Bool.and_eq_true,both]
  simp [List.mem_flatMap,
    carry_iff (lefts_iff x),carry_iff (days_iff x),Pairing,and_assoc]

/-! ## Local contact after the edits

Retain exactly the extensions of a covered rule at a vowel contact.
The candidates are independent of the input's left vowel.
-/

def window (a b : Phone) (out : Span) : Sandhi.Window :=
  ⟨.ordinary a,.ordinary b,true,out.map Sandhi.Letter.ordinary⟩

def contacts (a b : Phone) : List Span :=
  if a.vowel && b.vowel then
    if b = .p .a then
      offer (Sandhi.homogeneous (window a b [.aa])) [.aa] ++
      ([Sound.y,.v,.r,.l].flatMap fun seg =>
        offer (Sandhi.beforeVowel Sandhi.yan (window a b [.p seg,b])) [.p seg,b])
    else []
  else [[a,b]]

def Meeting (a b : Phone) (out : Span) :=
  (¬ (a.vowel = true ∧ b.vowel = true) ∧ out = [a,b]) ∨
  (a.vowel = true ∧ b = .p .a ∧
    (((a = .p .a ∨ a = .aa) ∧ out = [.aa]) ∨
     ((a = .p .i ∨ a = .ii) ∧ out = [.p .y,b]) ∨
     ((a = .p .u ∨ a = .uu) ∧ out = [.p .v,b]) ∨
     ((a = .p .«ṛ» ∨ a = .rr) ∧ out = [.p .r,b]) ∨
     (a = .p .«ḷ» ∧ out = [.p .l,b])))

private theorem fusion (a : Phone) :
    Sandhi.homogeneous (window a (.p .a) [.aa]) = true ↔ a = .p .a ∨ a = .aa := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  cases a <;> simp [Sandhi.Homogeneous,window,Sandhi.Family,Sandhi.Letter.base,
    Sandhi.aa,Sandhi.ii,Sandhi.uu,Sandhi.rr,Phone.radical]

private theorem glide (a : Phone) (seg : Sound) :
    Sandhi.beforeVowel Sandhi.yan (window a (.p .a) [.p seg,.p .a]) = true ↔
      (a.radical = .i ∧ seg = .y) ∨ (a.radical = .u ∧ seg = .v) ∨
      (a.radical = .«ṛ» ∧ seg = .r) ∨ (a.radical = .«ḷ» ∧ seg = .l) := by
  rw [Sandhi.exactGlide.iff_spec]
  simp [Sandhi.BeforeVowel,Sandhi.Ac,Sandhi.MapsTo,Sandhi.yanRows,window,
    Sandhi.Letter.base,Sandhi.basic,Sandhi.Short,or_and_right,and_or_left,exists_or,and_assoc,
    exists_and_left]

theorem contacts_iff (a b : Phone) (out : Span) :
    out ∈ contacts a b ↔ Meeting a b out := by
  by_cases e : b = .p .a
  · subst b
    have v : Phone.vowel (.p .a) = true := rfl
    by_cases av : a.vowel = true
    · simp only [contacts,av,v,Bool.and_self,if_true,List.mem_append,
        List.flatMap_cons,List.flatMap_nil,List.mem_nil_iff,or_false,offered,fusion,
        glide,Meeting,and_self,not_true_eq_false,false_and,false_or,true_and]
      cases a <;> simp [Phone.radical]
    · simp [contacts,Meeting,av]
  · by_cases h : a.vowel = true ∧ b.vowel = true <;>
      simp [contacts,Bool.and_eq_true,e,Meeting,h]

def join (l : Edge) : Span → List Span
  | [] => []
  | b :: bs => (contacts l.2 b).map fun mid => l.1 ++ mid ++ bs

def run (x : Input) := (pairs x).flatMap fun p => join p.1 p.2

def Result (x : Input) (word : Span) :=
  ∃ l b bs mid, Pairing x l (b :: bs) ∧ Meeting l.2 b mid ∧ word = l.1 ++ mid ++ bs

-- connects: Panini.Certified.FirstMembers | Panini.Certified.Sandhi | complete | The edits on both spans expose the actual contact for shared-vowel contraction or glide formation while retaining the surrounding phones.
theorem complete (x : Input) (word : Span) : word ∈ run x ↔ Result x word := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨⟨l,_|⟨b,bs⟩⟩,p,h⟩
    · contradiction
    obtain ⟨mid,e,rfl⟩ := List.mem_map.mp h
    exact ⟨l,b,bs,mid,(pairs_iff ..).mp p,(contacts_iff ..).mp e,rfl⟩
  · rintro ⟨l,b,bs,mid,p,h,rfl⟩
    exact ⟨(l,b :: bs),(pairs_iff ..).mpr p,List.mem_map.mpr
      ⟨mid,(contacts_iff ..).mpr h,rfl⟩⟩

/-! ## Junction checks

The duk contrast in Batch.B149 is computed with the same input on
both paths. Either d intervenes or the two a vowels meet. The day
and añc examples end before any subsequent loss or inflection.
-/

private def purposeInput : Input :=
  {base := {key := "anya",front := anya.1,following := .member "artha"},
   right := [.p .a,.p .r,.p .th,.p .a],relation := .dative}

example : run purposeInput =
    [[.p .a,.p .n,.p .y,.p .a,.p .d,.p .a,.p .r,.p .th,.p .a],
     [.p .a,.p .n,.p .y,.aa,.p .r,.p .th,.p .a]] ∧
    run {purposeInput with relation := .genitive} = [] := by decide

private def crossing : Input :=
  {base := {key := "tiras",front := [.p .t,.p .i,.p .r,.p .a],last := .p .s,
            following := .member "añc",derivedWith := "kvin"},
   silent := true,right := [.p .a,.p .«ñ»,.p .c]}

example : run crossing = [[.p .t,.p .i,.p .r,.p .y,.p .a,.p .«ñ»,.p .c]] ∧
    run {crossing with silent := false} = [] ∧
    run {crossing with base := {crossing.base with lostA := true},right := [.p .c]} = [] := by
  decide

private def twoDays : Input :=
  {base := {key := "dvi",front := [.p .d,.p .v],last := .p .i,following := .member "ahna"},
   numeral := true,outer := "ṅi",right := ahna}

example : run twoDays =
    [[.p .d,.p .v,.p .y,.p .a,.p .h,.p .a,.p .n],
     [.p .d,.p .v,.p .y,.p .a,.p .h,.p .n,.p .a]] ∧
    run {twoDays with outer := "su"} = [] := by decide

/-- A joint test of the numeral analysis and the Vedic extension.
The two 110 allomorphs survive. The independent change to aṣṭā
is invisible after contraction with the initial a of either.
This is a constructed input, without a claim of textual occurrence. -/
private def eightDays : Input :=
  {twoDays with base := {key := "aṣṭan",front := [.p .a,.p .«ṣ»,.p .«ṭ»],
                         following := .member "ahna",register := .vedicProse}}

example :
    let ordinary := {eightDays with base := {eightDays.base with register := .ordinary}}
    lefts ordinary = [] ∧
    lefts eightDays = [([.p .a,.p .«ṣ»,.p .«ṭ»],.aa)] ∧
    run ordinary = run eightDays ∧
    run eightDays =
      [[.p .a,.p .«ṣ»,.p .«ṭ»,.aa,.p .h,.p .a,.p .n],
       [.p .a,.p .«ṣ»,.p .«ṭ»,.aa,.p .h,.p .n,.p .a]] := by decide

private def gift : Input :=
  {base := {key := "ni",front := [.p .n],last := .p .i,role := .preverb,
            following := .member "tta",replacementOf := "dā",derivedWith := "kta"},
   right := [.p .t,.p .t,.p .a]}

example : run gift = [[.p .n,.ii,.p .t,.p .t,.p .a]] ∧
    run {gift with right := [.p .d,.p .a]} = [] ∧
    run {gift with base := {gift.base with connected := false}} = [] := by decide

/-- An overlap of 119 and 131 at a single matup, before later
changes in the suffix. The complete span determines the count. -/
private def deity : Input :=
  {base := {key := "indriya",front := [.p .i,.p .n,.p .d,.p .r,.p .i,.p .y],
            name := true,register := .otherMantra,following := .suffix "matup"},
   right := [.p .m,.p .a,.p .t]}

example : many (focus deity) = true ∧ mantraMat (focus deity) = true ∧
    run deity = [[.p .i,.p .n,.p .d,.p .r,.p .i,.p .y,.aa,.p .m,.p .a,.p .t]] ∧
    run {deity with base := {deity.base with name := false,register := .ordinary}} = [] := by
  decide

/-! ## The vowel exposed by loss of internal ḍh

Read the two visible consonants before 8.3.13, after any earlier
changes producing them. For ordinary forms the post-consonantal
material is given (as in Batch.B149). For the two endings singled
out by 113, use vā after ḍh for ktvā and ā for the citation with tṛc.
Only the unprefixed sah window sa + ḍh + ḍh is tested for the special
whole forms. The other roots and samprasāraṇa windows are supplied
with the actual prevailing vowel. This pass concerns the doubled
ḍh cases alone.
-/

structure Double where
  root : String
  edge : Edge
  x : Sound := .«ḍh»
  y : Sound := .«ḍh»
  joined : Bool := true
  pada : Bool := false
  nigama : Bool := false
  ending : Ending := .other
  rest : Span := []

def doubleSite (d : Double) : Sibilants.Contact :=
  {x := Sibilants.lit d.x,y := Sibilants.lit d.y,connected := d.joined,
   endPada := d.pada,startPada := false,out := ⟨[],[Sibilants.lit d.y]⟩}

def Twin (d : Double) :=
  d.joined = true ∧ d.pada = false ∧ d.x = .«ḍh» ∧ d.y = .«ḍh»

theorem twin_iff (d : Double) :
    SibilantLimits.twinDh (doubleSite d) = true ↔ Twin d := by
  simp [SibilantLimits.exactTwinDh.iff_spec,SibilantLimits.TwinDhSpec,
    doubleSite,Twin,Sibilants.lit,Sibilants.Lost]

def loss (d : Double) (v : Phone) : Loss :=
  {root := d.root,prev := d.edge.2,lost := d.x,survivor := some d.y,out := v}

def appendTail (d : Double) (v : Phone) :=
  d.edge.1 ++ [v,.p d.y] ++ match d.ending with
    | .ktva => [.p .v,.aa]
    | .trcCitation => [.aa]
    | .other => d.rest

def takesO (d : Double) :=
  (d.root = "sah" ∨ d.root = "vah") ∧ (d.edge.2 = .p .a ∨ d.edge.2 = .aa)

def Compensates (d : Double) (v : Phone) :=
  ((d.edge.2 = .p .a ∨ d.edge.2 = .aa) ∧ v = .aa) ∨
  ((d.edge.2 = .p .i ∨ d.edge.2 = .ii) ∧ v = .ii) ∨
  ((d.edge.2 = .p .u ∨ d.edge.2 = .uu) ∧ v = .uu)

def ordinary (d : Double) :=
  if changeO (loss d (.p .o)) then [appendTail d (.p .o)]
  else ([Phone.aa,.ii,.uu].filter fun v => lengthAn (loss d v)).map (appendTail d)

def Ordinary (d : Double) (out : Span) :=
  (takesO d ∧ out = appendTail d (.p .o)) ∨
  (¬ takesO d ∧ ∃ v, Compensates d v ∧ out = appendTail d v)

theorem ordinary_iff (d : Double) (t : Twin d) (out : Span) :
    out ∈ ordinary d ↔ Ordinary d out := by
  have follows (v : Phone) : FollowsLoss (loss d v) := Or.inl ⟨t.2.2.1,congrArg some t.2.2.2⟩
  have special : changeO (loss d (.p .o)) = true ↔ takesO d := by
    rw [exactChangeO.iff_spec,ChangeO,and_iff_right (follows _)]
    simp [loss,takesO]
  have permitted (v : Phone) : lengthAn (loss d v) = true ↔ Compensates d v := by
    rw [exactAn.iff_spec,LongAn,and_iff_right (follows _)]
    rfl
  by_cases h : takesO d
  · simp [ordinary,special,h,Ordinary]
  · simp only [ordinary,special,h,if_false,Ordinary,false_and,not_false_eq_true,
      true_and,false_or,List.mem_map,List.mem_filter,permitted]
    constructor
    · rintro ⟨v,⟨_,c⟩,e⟩
      exact ⟨v,c,e.symm⟩
    · rintro ⟨v,c,e⟩
      refine ⟨v,⟨?_,c⟩,e.symm⟩
      rcases c with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

def sacredWords (d : Double) :=
  let test := fun word => sacred ⟨d.root,d.nigama,d.ending,word⟩
  if d.edge = sa then
    offer (test "sāḍhyai") [Phone.p .s,.aa,.p .«ḍh»,.p .y,.p .ai] ++
    offer (test "sāḍhvā") [.p .s,.aa,.p .«ḍh»,.p .v,.aa] ++
    offer (test "sāḍhā") [.p .s,.aa,.p .«ḍh»,.aa]
  else []

def Quoted (d : Double) (out : Span) :=
  d.edge = sa ∧ d.nigama = true ∧ d.root = "sah" ∧
    ((d.ending = .ktva ∧
        (out = [.p .s,.aa,.p .«ḍh»,.p .y,.p .ai] ∨
         out = [.p .s,.aa,.p .«ḍh»,.p .v,.aa])) ∨
     (d.ending = .trcCitation ∧ out = [.p .s,.aa,.p .«ḍh»,.aa]))

theorem sacred_iff (d : Double) (out : Span) :
    out ∈ sacredWords d ↔ Quoted d out := by
  simp [sacredWords,List.mem_ite_nil_right,offered,exactSacred.iff_spec,
    SacredSpec,Quoted,and_or_left,and_assoc,or_assoc]

def reduced (d : Double) :=
  if SibilantLimits.twinDh (doubleSite d) then
    if (sacredWords d).isEmpty then ordinary d else sacredWords d
  else []

def Reduced (d : Double) (out : Span) :=
  Twin d ∧ (Quoted d out ∨ (¬ (∃ word, Quoted d word) ∧ Ordinary d out))

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.FirstMembers | reduced_iff | A genuine internal ḍh loss exposes the preceding vowel to ordinary length, o substitution or the whole-form nigama override.
theorem reduced_iff (d : Double) (out : Span) :
    out ∈ reduced d ↔ Reduced d out := by
  rw [reduced,List.mem_ite_nil_right,twin_iff,Reduced]
  refine and_congr_right fun t => ?_
  by_cases h : ∃ v, Quoted d v
  · simp [empty_iff (sacred_iff d),h,sacred_iff]
  · have n : ¬ Quoted d out := fun e => h ⟨out,e⟩
    simp [empty_iff (sacred_iff d),h,n,ordinary_iff d t]

private def endure : Double := {root := "sah",edge := sa,ending := .ktva}

example : reduced endure = [[.p .s,.p .o,.p .«ḍh»,.p .v,.aa]] ∧
    reduced {endure with nigama := true} =
      [[.p .s,.aa,.p .«ḍh»,.p .y,.p .ai],[.p .s,.aa,.p .«ḍh»,.p .v,.aa]] ∧
    reduced {endure with nigama := true,ending := .trcCitation} =
      [[.p .s,.aa,.p .«ḍh»,.aa]] ∧
    reduced {endure with y := .r} = [] ∧ reduced {endure with pada := true} = [] := by
  decide

example : reduced {root := "vah",edge := ([.p .v],.p .a),rest := [.p .u,.p .m]} =
      [[.p .v,.p .o,.p .«ḍh»,.p .u,.p .m]] ∧
    reduced {root := "vah",edge := ([],.p .u),rest := [.p .a]} =
      [[.uu,.p .«ḍh»,.p .a]] := by decide

end Panini.Whole.LeftContact
