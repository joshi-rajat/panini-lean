import Panini.Whole.NorthPlace
import Panini.Certified.VrddhiBases
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi

/-!
# Where a directional place derivative takes vṛddhi

Use a linked śaiṣika locative and NorthPlace's competition, with the
uncontracted compound as its lexical key. The same directional sense
informs both the Madra grant and the site of vṛddhi. In a village name
such as pūrva + iṣukāmaśamī, the second member must be graded *before*
coalescence. The changed ai, in place of i, now requires 6.1.88.

Kāśikā on the country names, the part reading of pūrva, Madra and
the village reading at 14. Follow Bālamanoramā at 14 for ordinary
aṇ on the named whole, and the Nyāsa there on the order of junction.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.88.htm

Inputs supply an analysed two-member compound, the locative dependency
to check and a semantic reading. Countries here are plural-only and
villages are proper names of the entire compound. The second member
begins with consonants or short i or u. SLP1, joined speech, no other
affix or grade competitor, no special hiatus or consonant treatment.
This excludes city readings, su, the 7.3.24–25 competitors, other
lexical exceptions and taddhita senses outside NorthPlace. The output
retains the licensed technical affix beside the internally joined aṅga.
No suffix substitution, final vowel loss, outer sandhi, accent or
inflection is performed.
-/

namespace Panini.Whole.EasternBase

open Certified
open VrddhiBases (Member Nucleus Text Word name Answer render Target form)
open NorthPlace (Plan)
open Sandhi (basic)

inductive Reading where
  | east | west | part | all | half
  deriving DecidableEq

def left : Reading → Member
  | .east | .part => ⟨['p'],.uu,"rva".toList⟩
  | .west => ⟨[],.a,"para".toList⟩
  | .all => ⟨['s'],.a,"rva".toList⟩
  | .half => ⟨[],.a,"rDa".toList⟩

def directional (r : Reading) := r == .east || r == .west

structure Input where
  reading : Reading
  second : Member
  country : Bool
  eastern : Bool := false
  ending : Fin 21 := 18
  source : Nat := 1
  focus : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  index : List RegionalDerivation.Entry := []

def request (q : Input) : NorthPlace.Request where
  support := ⟨⟨q.source,name (left q.reading) ++ name q.second,.sup q.ending⟩,
    q.focus,q.order,q.links⟩
  index := q.index
  locality := if q.country then .janapada else .village
  region := if q.eastern then .east else .other
  numbers := if q.country then [.plural] else [.singular,.dual,.plural]
  proper := !q.country
  compound := some ⟨name (left q.reading),name q.second,directional q.reading⟩

def excluded := ["nagara","jaNgala","Denu","valaja"]

def Shape (q : Input) :=
  (∀ c ∈ q.second.onset, c ∉ Batch.B175.vowels) ∧
  (q.second.onset = [] → q.second.vowel = .i ∨ q.second.vowel = .u) ∧
  name q.second ∉ excluded

def shape (q : Input) :=
  !q.second.onset.any Batch.B175.vowels.contains &&
  (!q.second.onset.isEmpty || q.second.vowel == .i || q.second.vowel == .u) &&
  !excluded.contains (name q.second)

theorem shape_iff (q : Input) : shape q = true ↔ Shape q := by
  by_cases h : q.second.onset = [] <;>
    simp [shape, Shape, h, ← Bool.not_eq_true, List.any_eq_true, and_assoc]

/-! The two local APIs spell markers differently. Decode only actual
nominal winners. In particular, cha does not have either marker. -/

def palatals : List Plan :=
  [.plain "añ",.plain "vuñ",.plain "ña",.plain "ṭhañ",.plain "ñiṭha"]

def Raises (p : Plan) := p = .plain "aṇ" ∨ p ∈ palatals

def inventory (p : Plan) := Raises p ∨ p = .plain "cha"

private theorem initial_known {i : NorthPlace.Request} {xs : Batch.B163.Stem}
    {v : Bool} {p : Plan} (h : NorthPlace.Initial i xs v p) : inventory p := by
  obtain ⟨t,rfl,g⟩ := h
  rcases g with ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩ | ⟨_,w⟩
  · exact .inr rfl
  · exact .inl (.inl rfl)
  rcases w with (⟨_,rfl⟩|k) | ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · exact .inl (.inl rfl)
  · have m := PlaceNames.within_alternatives k
    simp [PlaceNames.alternatives] at m
    rcases m with rfl|rfl|rfl <;> simp [inventory,Raises,palatals]
  · exact .inr rfl
  · exact .inl (.inl rfl)

private theorem notBhavat (q : Input) : (request q).stem ≠ "Bavat" := by
  intro e
  have a := congrArg (fun s : String => s.toList.head?) e
  change (Word (left q.reading) ++ Word q.second).head? = some 'B' at a
  cases r : q.reading <;> rw [r] at a
  all_goals first
    | exact (by decide : some 'p' ≠ some 'B') a
    | exact (by decide : some 'a' ≠ some 'B') a
    | exact (by decide : some 's' ≠ some 'B') a

theorem known {q : Input} {t : NorthPlace.Result}
    (h : t ∈ NorthPlace.grammar.outputs (request q)) : inventory t.2.2 := by
  obtain ⟨_,_,_,_,_,_,p⟩ := (NorthPlace.complete _ _).mp h
  have nb := notBhavat q
  have c : ¬ NorthPlace.Clock (request q) := by simp [NorthPlace.Clock, request]
  have d : ¬ NorthPlace.Indeclinable (request q) := by simp [NorthPlace.Indeclinable, request]
  simp only [NorthPlace.Policy,NorthPlace.Priority,c,d,nb,and_false,not_false_eq_true,
    false_and,true_and,false_or] at p
  rcases p with ⟨_,e⟩ | ⟨_,⟨_,e⟩ | ⟨_,⟨_,e⟩ | ⟨_,⟨_,e⟩ | ⟨_,⟨_,e⟩ | ⟨_,k⟩⟩⟩⟩⟩
  all_goals first | exact initial_known k | rw [e]; simp [inventory,Raises,palatals]

def key : Plan → String
  | .plain s | .tut s => s

def affix (p : Plan) : VrddhiBases.Affix :=
  ⟨.taddhita, if p = .plain "aṇ" then ['R'] else if palatals.contains p then ['Y'] else [],key p⟩

def suffix (p : Plan) : VerbAlternation.Suffix where
  cls := .taddhita
  text := if p = .plain "vuñ" then "vu".toList else
    if p = .plain "ṭhañ" then "Wa".toList else
    if p = .plain "ñiṭha" then "iWa".toList else
    if p = .plain "cha" then "Ca".toList else ['a']
  marks := if p = .plain "aṇ" then [.nn] else if palatals.contains p then [.ny] else []

private theorem grades (p : Plan) :
    (VrddhiBases.Marked (affix p) ↔ Raises p) ∧
    (VerbAlternation.Marked (suffix p) ↔ Raises p) := by
  by_cases n : p = .plain "aṇ" <;> by_cases y : p ∈ palatals <;>
    simp [VrddhiBases.Marked,VrddhiBases.Ny,VerbAlternation.Marked,affix,suffix,
      Raises,n,y,List.contains_iff_mem]

def facts (q : Input) : List VrddhiBases.Fact :=
  (if directional q.reading then [.direction] else []) ++
  (if q.country then [.country] else [.villageName]) ++
  (if q.eastern then [.eastern] else [])

def site (q : Input) (p : Plan) : VrddhiBases.Query :=
  let l := left q.reading
  ⟨l,q.second,affix p,facts q,⟨false,true,Word l,render true q.second⟩⟩

def special (q : Input) (p : Plan) :=
  let s := site q p
  VrddhiBases.countryRun s || VrddhiBases.directionRun s || VrddhiBases.easternRun s

def Direction (q : Input) := q.reading = .east ∨ q.reading = .west

def Shift (q : Input) :=
  (q.country = true ∧ (q.reading = .all ∨ q.reading = .half)) ∨
  (Direction q ∧ ((q.country = true ∧ name q.second ≠ "madra") ∨
    (q.country = false ∧ q.eastern = true)))

private theorem second_target (q : Input) (p : Plan) : Target (site q p) false true :=
  (VrddhiBases.form_iff _ _ _).mp rfl

private theorem lexical (r : Reading) :
    (name (left r) = "su" ∨ name (left r) = "sarva" ∨ name (left r) = "arDa") ↔
      r = .all ∨ r = .half := by cases r <;> decide

theorem special_iff (q : Input) (p : Plan) :
    special q p = true ↔ Raises p ∧ Shift q := by
  simp only [special,Bool.or_eq_true,VrddhiBases.exactCountry.iff_spec,
    VrddhiBases.exactDirection.iff_spec,VrddhiBases.exactEastern.iff_spec,
    VrddhiBases.Country,VrddhiBases.Direction,VrddhiBases.Eastern,second_target,
    and_true,← and_or_left]
  simp only [site, (grades p).1, lexical]
  cases r : q.reading <;> cases h : q.country <;> cases e : q.eastern <;>
    simp [facts,Shift,Direction,directional,r,h,e]

def ordinarySite (q : Input) (p : Plan) : VerbAlternation.Site :=
  let l := left q.reading
  {left := l.onset, trial := VrddhiBases.sound l.vowel, right := l.rest ++ Word q.second,
   a := suffix p, out := render true l ++ Word q.second}

private theorem initial_sound (r : Reading) :
    (∀ c ∈ (left r).onset, c ∉ Batch.B175.vowels) ∧
    VerbAlternation.Raised (VrddhiBases.sound (left r).vowel)
      (VrddhiBases.raiseVowel (left r).vowel) := by
  cases r <;> simp [left,VerbAlternation.Raised] <;> decide

theorem ordinary_iff (q : Input) (p : Plan) :
    VerbAlternation.initialRun (ordinarySite q p) = true ↔ Raises p := by
  rw [VerbAlternation.exactInitial.iff_spec]
  have t := initial_sound q.reading
  exact ⟨fun h => (grades p).2.mp h.2.1, fun h => ⟨rfl,(grades p).2.mpr h,t.1,
    _,t.2,by simp [ordinarySite,render,List.append_assoc]⟩⟩

/-- The whole-base proposal remains available for Madra. The specific
rule for the second member excludes simultaneous application to both. -/
def applyGrade (q : Input) (p : Plan) : Answer :=
  if special q p then (site q p).proposed
  else form (site q p) (VerbAlternation.initialRun (ordinarySite q p),false)

def Placement (q : Input) (p : Plan) (a : Answer) :=
  let s := {site q p with proposed := a}
  (Raises p ∧ Shift q ∧ Target s false true) ∨
  (Raises p ∧ ¬Shift q ∧ Target s true false) ∨
  (¬Raises p ∧ Target s false false)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | placement_iff | A marked taddhita grades the initial vowel of the entire compound only when the second-member rule loses.
theorem placement_iff (q : Input) (p : Plan) (a : Answer) :
    a = applyGrade q p ↔ Placement q p a := by
  simp only [Placement,← VrddhiBases.form_iff, applyGrade]
  by_cases y : Raises p
  · have u := (ordinary_iff q p).mpr y
    by_cases k : Shift q
    · rw [if_pos ((special_iff q p).mpr ⟨y,k⟩)]
      simp [y,k,form,site,render]
    · have ns := mt (special_iff q p).mp (fun s => k s.2)
      simp [ns,y,u,k,form]
  · have u := Bool.eq_false_iff.mpr (mt (ordinary_iff q p).mp y)
    have ns := mt (special_iff q p).mp (fun s => y s.1)
    simp [ns,y,u,form]

/-! A separate junction step reads only the two surviving spellings.
On the supported vowel-initial members i and u, the only possible
changed initial vowels are ai and au. Consonants carry through. -/

def pauseFree (x output : Sound) : Sandhi.Window :=
  ⟨basic .a,basic x,true,[basic output]⟩

def joint (x : Sound) : Option Char :=
  if Sandhi.basicGuna (pauseFree x .e) then some 'e'
  else if Sandhi.basicGuna (pauseFree x .o) then some 'o'
  else if Sandhi.elevated (pauseFree x .ai) then some 'E'
  else if Sandhi.elevated (pauseFree x .au) then some 'O'
  else none

private theorem rules (x : Sound) :
    (Sandhi.basicGuna (pauseFree x .e) = true ↔ x = .i) ∧
    (Sandhi.basicGuna (pauseFree x .o) = true ↔ x = .u) ∧
    (Sandhi.elevated (pauseFree x .ai) = true ↔ x = .e ∨ x = .ai) ∧
    (Sandhi.elevated (pauseFree x .au) = true ↔ x = .o ∨ x = .au) := by
  simp only [Sandhi.exactGuna.iff_spec,Sandhi.exactVrddhi.iff_spec]
  simp [Sandhi.Guna,Sandhi.Elevated,Sandhi.A,Sandhi.Graded,Sandhi.Ec,pauseFree,
    Sandhi.Letter.base,basic,Batch.B126.Phone.radical,Sandhi.gunaRows,Sandhi.vrddhiRows]
  cases x <;> simp

def contact (c : Char) := (Grammar.Phonemes.readSound? c).bind joint

def Splice (c : Char) (z : Option Char) :=
  (c = 'i' ∧ z = some 'e') ∨ (c = 'u' ∧ z = some 'o') ∨
  ((c = 'e' ∨ c = 'E') ∧ z = some 'E') ∨
  ((c = 'o' ∨ c = 'O') ∧ z = some 'O') ∨
  (c ∉ ['i','u','e','E','o','O'] ∧ z = none)

theorem contact_iff (c : Char) (z : Option Char) :
    z = contact c ↔ Splice c z := by
  unfold contact
  cases h : Grammar.Phonemes.readSound? c with
  | none =>
    have no (x : Sound) : c ≠ Batch.B165.letter x := by
      intro e
      rw [(Grammar.Phonemes.readSound_iff c x).mpr e.symm] at h
      contradiction
    have i : c ≠ 'i' := no .i
    have u : c ≠ 'u' := no .u
    have e : c ≠ 'e' := no .e
    have o : c ≠ 'o' := no .o
    have ai : c ≠ 'E' := no .ai
    have au : c ≠ 'O' := no .au
    simp [Splice,i,u,e,o,ai,au]
  | some x =>
    have e := (Grammar.Phonemes.readSound_iff _ _).mp h
    obtain ⟨a,b,d,f⟩ := rules x
    rw [← e]
    have g₁ : Sandhi.basicGuna (pauseFree x .e) = (x == .i) :=
      Bool.eq_iff_iff.mpr (a.trans beq_iff_eq.symm)
    have g₂ : Sandhi.basicGuna (pauseFree x .o) = (x == .u) :=
      Bool.eq_iff_iff.mpr (b.trans beq_iff_eq.symm)
    have v₁ : Sandhi.elevated (pauseFree x .ai) = (x == .e || x == .ai) := by
      apply Bool.eq_iff_iff.mpr
      simp [d]
    have v₂ : Sandhi.elevated (pauseFree x .au) = (x == .o || x == .au) := by
      apply Bool.eq_iff_iff.mpr
      simp [f]
    change z = joint x ↔ _
    rw [joint,g₁,g₂,v₁,v₂]
    cases x <;> simp [Splice,Batch.B165.letter]

def join (a : Answer) : Text :=
  match a.right with
  | [] => a.left
  | c :: rest =>
    match contact c with
    | some z => a.left.dropLast ++ z :: rest
    | none => a.left ++ c :: rest

def Joined (a : Answer) (w : Text) :=
  ∃ u c v z, a.left = u ++ ['a'] ∧ a.right = c :: v ∧ Splice c z ∧
    ((z = none ∧ w = u ++ 'a' :: c :: v) ∨
    ∃ y, z = some y ∧ w = u ++ y :: v)

private theorem segments (q : Input) (p : Plan) :
    ∃ u c v, (applyGrade q p).left = u ++ ['a'] ∧ (applyGrade q p).right = c :: v := by
  have l (b : Bool) : ∃ u, render b (left q.reading) = u ++ ['a'] := by
    refine ⟨(render b (left q.reading)).dropLast,?_⟩
    cases q.reading <;> cases b <;> rfl
  have r (b : Bool) : ∃ c v, render b q.second = c :: v := by
    apply List.exists_cons_of_ne_nil
    cases b <;> cases h : q.second.vowel <;>
      simp [render,Word,VrddhiBases.raiseVowel,VrddhiBases.sound,h,Batch.B171.gradeVowel]
  have both (x y : Bool) :
      ∃ u c v, render x (left q.reading) = u ++ ['a'] ∧ render y q.second = c :: v := by
    obtain ⟨u,h⟩ := l x
    obtain ⟨c,v,k⟩ := r y
    exact ⟨u,c,v,h,k⟩
  unfold applyGrade
  split
  · exact both false true
  · exact both (VerbAlternation.initialRun (ordinarySite q p)) false

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.Sandhi | join_iff | Guṇa and vṛddhi compete at the actual post-grade edge, and both outer strings survive the single replacement.
theorem join_iff (q : Input) (p : Plan) (w : Text) :
    w = join (applyGrade q p) ↔ Joined (applyGrade q p) w := by
  obtain ⟨u,c,v,l,r⟩ := segments q p
  constructor
  · rintro rfl
    refine ⟨u,c,v,contact c,l,r,(contact_iff _ _).mp rfl,?_⟩
    cases h : contact c <;> simp [join,l,r,h]
  · rintro ⟨u',c',v',z,l',r',k,g⟩
    obtain rfl := List.append_cancel_right (l.symm.trans l')
    obtain ⟨rfl,rfl⟩ := List.cons.inj (r.symm.trans r')
    have e := (contact_iff _ _).mpr k
    rcases g with ⟨rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> simp [join,l,r,← e]

/-- Test the order of operations on an arbitrary i-initial member.
Joining early loses the ai of the actual derivation. -/
-- connects: Panini.Certified.VrddhiBases | Panini.Certified.Sandhi | grade_before_contact | A transferred grade turns an a plus i guṇa site into a compulsory a plus ai vṛddhi site before any suffix operation.
theorem grade_before_contact (q : Input) (p : Plan) (onset : q.second.onset = [])
    (vowel : q.second.vowel = .i) (marked : Raises p) (shift : Shift q) :
    join (applyGrade q p) = (Word (left q.reading)).dropLast ++ 'E' :: q.second.rest ∧
    join (applyGrade q p) ≠ join (form (site q p) (false,false)) := by
  have right := (special_iff q p).mpr ⟨marked,shift⟩
  have high : contact 'E' = some 'E' := by decide
  have mid : contact 'i' = some 'e' := by decide
  have grade : VrddhiBases.raiseVowel .i = ['E'] := rfl
  simp [join,applyGrade,right,form,site,render,Word,onset,vowel,grade,
    VrddhiBases.sound,high,mid]

abbrev Output := NorthPlace.Result × Text

def Domain (q : Input) := Shape q ∧ NorthPlace.Accepted (request q)

def Derives (q : Input) (a : Answer) (o : Output) :=
  Shape q ∧ (∃ v, NorthPlace.Allows (request q) v o.1) ∧
    Placement q o.1.2.2 a ∧ Joined a o.2

def run (q : Input) : List (Answer × Output) :=
  if shape q then
    (NorthPlace.grammar.outputs (request q)).map fun t =>
      let a := applyGrade q t.2.2
      (a,t,join a)
  else []

-- connects: Panini.Whole.NorthPlace | Panini.Certified.VrddhiBases | run_iff | Qualified place choices and their real markers determine both grade sites before the changed members coalesce.
theorem run_iff (q : Input) (a : Answer) (o : Output) :
    (a,o) ∈ run q ↔ Derives q a o := by
  obtain ⟨t,w⟩ := o
  unfold run
  split
  · rename_i ok
    have s := (shape_iff q).mp ok
    rw [List.mem_map]
    constructor
    · rintro ⟨b,h,e⟩
      cases e
      exact ⟨s,(NorthPlace.complete _ _).mp h,(placement_iff _ _ _).mp rfl,
        (join_iff _ _ _).mp rfl⟩
    · rintro ⟨_,h,g,k⟩
      have e : a = applyGrade q t.2.2 := (placement_iff _ _ _).mpr g
      subst a
      have eq : w = join (applyGrade q t.2.2) := (join_iff _ _ _).mpr k
      exact ⟨t,(NorthPlace.complete _ _).mpr h,by rw [eq]⟩
  · rename_i no
    simp [Derives,mt (shape_iff q).mpr no]

theorem progress (q : Input) : Domain q ↔ ∃ a o, Derives q a o := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨v,t,k⟩ := (NorthPlace.progress _).mp h
    let a := applyGrade q t.2.2
    exact ⟨a,(t,join a),s,⟨v,k⟩,(placement_iff _ _ _).mp rfl,(join_iff _ _ _).mp rfl⟩
  · rintro ⟨_,o,s,⟨v,k⟩,_⟩
    exact ⟨s,(NorthPlace.progress _).mpr ⟨v,o.1,k⟩⟩

def grammar : Pass Input Answer Output where
  accepts := Domain
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

theorem complete (q : Input) (o : Output) :
    o ∈ grammar.outputs q ↔ ∃ a, Derives q a o := grammar.realizes q o

/-- Every selected attachment completes and has a unique grade and
junction. No successful alternative masks a failed continuation. -/
theorem continuation (q : Input) (s : Shape q) (t : NorthPlace.Result)
    (h : t ∈ NorthPlace.grammar.outputs (request q)) :
    ∃ a w, (a,t,w) ∈ run q ∧
      ∀ b y, (b,t,y) ∈ run q → b = a ∧ y = w := by
  let a := applyGrade q t.2.2
  refine ⟨a,join a,(run_iff _ _ _).mpr
    ⟨s,(NorthPlace.complete _ _).mp h,(placement_iff _ _ _).mp rfl,(join_iff _ _ _).mp rfl⟩,?_⟩
  intro b y k
  obtain ⟨_,_,g,j⟩ := (run_iff _ _ _).mp k
  have e : b = a := (placement_iff _ _ _).mpr g
  subst b
  exact ⟨rfl,(join_iff _ _ _).mpr j⟩

/-- Structural finite scans in the place pass, followed by three
bounded exception tests, the ordinary grade test and at most four
junction tests per retained choice. No recursive resubmission. -/
theorem bounded (q : Input) : (run q).length ≤ 4 := by
  unfold run
  split
  · rw [List.length_map]
    exact (NorthPlace.bounded _).1
  · decide

/-- A directional instance of the lexical exception loses both the
territorial vuñ and the second-member target. -/
theorem madra (q : Input) (land : q.country = true) (d : Direction q)
    (m : name q.second = "madra") (o : Output) :
    o ∈ grammar.outputs q ↔ Domain q ∧
      o = (NorthPlace.attach (request q) (.plain "añ"),
        join (form (site q (.plain "añ")) (true,false))) := by
  have h : NorthPlace.Madra (request q) := by
    rcases d with de|de <;>
      simp [NorthPlace.Madra,NorthPlace.lex,Schools.Territory,Schools.OnlyPlural,
        request,land,directional,de,m]
  have nb := notBhavat q
  let t := NorthPlace.attach (request q) (.plain "añ")
  have winners := NorthPlace.madra_outcomes h rfl nb
  have shift : ¬ Shift q := by rcases d with de|de <;> simp [Shift,de,land,m]
  have chosen : applyGrade q t.2.2 = form (site q (.plain "añ")) (true,false) := by
    have y : Raises (.plain "añ") := .inr (by simp [palatals])
    change applyGrade q (.plain "añ") = _
    simp [applyGrade,special_iff,shift,(ordinary_iff q _).mpr y]
  rw [complete]
  obtain ⟨u,w⟩ := o
  constructor
  · rintro ⟨a,s,g,b,j⟩
    obtain ⟨k,e⟩ := (winners u).mp ((NorthPlace.complete _ _).mpr g)
    change u = t at e
    subst u
    have f : a = applyGrade q t.2.2 := (placement_iff _ _ _).mpr b
    subst a
    exact ⟨⟨s,k⟩,Prod.ext rfl (((join_iff q t.2.2 w).mpr j).trans (congrArg join chosen))⟩
  · rintro ⟨⟨s,k⟩,e⟩
    cases e
    refine ⟨applyGrade q t.2.2,s,(NorthPlace.complete _ _).mp ((winners t).mpr ⟨k,rfl⟩),
      (placement_iff _ _ _).mp rfl,(join_iff q t.2.2 _).mp ?_⟩
    exact congrArg join chosen.symm

private def pancala : Input :=
  {reading := .east,second := ⟨['p'],.a,"YcAla".toList⟩,country := true,ending := 20}

def village : Input :=
  {reading := .east,second := ⟨[],.i,"zukAmaSamI".toList⟩,country := false,eastern := true}

private def showForms (q : Input) :=
  (run q).map fun (a,t,w) => (t.2.2,a.first,a.second,String.mk w)

example : showForms pancala = [(.plain "vuñ",false,true,"pUrvapAYcAla")] ∧
    showForms {pancala with reading := .part} = [(.plain "vuñ",true,false,"pOrvapaYcAla")] ∧
    showForms {pancala with reading := .all} = [(.plain "vuñ",false,true,"sarvapAYcAla")] ∧
    showForms {pancala with second := ⟨['m'],.a,"dra".toList⟩} =
      [(.plain "añ",true,false,"pOrvamadra")] := by decide

/-- A geographical control changes the contact, even with the same
aṇ. The second reading is a controlled change of analysis. -/
example : showForms village = [(.plain "aṇ",false,true,"pUrvEzukAmaSamI")] ∧
    showForms {village with eastern := false} = [(.plain "aṇ",true,false,"pOrvezukAmaSamI")] ∧
    showForms {village with second := ⟨['k'],.r,"zRamfttikA".toList⟩} =
      [(.plain "aṇ",false,true,"pUrvakArzRamfttikA")] := by decide

theorem witness : Domain village := by
  apply (grammar.productive village).mpr
  change run village ≠ []
  decide

/-- Marker control for the grade stage alone. -/
example : applyGrade village (.plain "cha") =
    ⟨false,false,"pUrva".toList,"izukAmaSamI".toList⟩ := by decide

example : run {pancala with ending := 18} = [] ∧
    run {village with links := []} = [] ∧
    run {village with second := ⟨['i'],.u,"kAmaSamI".toList⟩} = [] ∧
    run {village with second := ⟨[],.a,"ra".toList⟩} = [] ∧
    run {village with second := ⟨['n'],.a,"gara".toList⟩} = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.EasternBase
