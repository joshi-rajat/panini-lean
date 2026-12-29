import Std

/-!
# Local stem changes in 7.4.4–23

The sūtra numbers refer to ashtadhyayi-com/data, revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, sutraani/data.txt.
Interpretation and examples follow the Kāśikāvṛtti and Nyāsa under the respective
sūtras in Sanskrit Documents, e.g.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.4.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.23.htm .

These functions operate on already segmented bases. Consonant strings in an
onset or coda represent single sounds, including aspirates such as "th".
A list of alternatives gives local outputs before further phonology. Identity
outside the local environment means only that this fragment makes no change.
The caller supplies affix identity, eligible lexical readings, reduplicative
material where needed and any preverbs. No affix generation or global ordering.
-/

namespace Panini.Batch.B177

abbrev Sounds := List String

inductive Vowel where
  | a | aa | i | ii | u | uu | vocalR | longR | e | o | au
  deriving DecidableEq, Repr

def Vowel.sound : Vowel → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī"
  | .u => "u" | .uu => "ū" | .vocalR => "ṛ" | .longR => "ṝ"
  | .e => "e" | .o => "o" | .au => "au"

structure Base where
  onset : Sounds
  vowel : Vowel
  coda : Sounds
  deriving DecidableEq, Repr

def Base.replace (b : Base) (xs : Sounds) : Sounds :=
  b.onset ++ xs ++ b.coda

def Base.sounds (b : Base) : Sounds := b.replace [b.vowel.sound]

/-- A mit augment goes after the last vowel, a kit augment at the end.
Here there is exactly one vowel in the base. -/
inductive Site where
  | mit | kit

def Base.insert (b : Base) (site : Site) (x : String) : Sounds :=
  match site with
  | .mit => b.replace [b.vowel.sound, x]
  | .kit => b.sounds ++ [x]

theorem augment_adds_one (b : Base) (site : Site) (x : String) :
    (b.insert site x).length = b.sounds.length + 1 := by
  cases site <;> simp [Base.insert, Base.replace, Base.sounds] <;> omega

/-! ## 7.4.4–8. Ṇi followed by caṅ

The input to the special upadhā operations already includes y or p for pā
(drink), sthā and ghrā. The copy has a consonantal onset and a vowel.
The ṛ/ṝ cases exhibit the competitors ir, ar, ār in Nyāsa on 7.4.7.
The ir stage for kṝt precedes further lengthening. The supplied copy is
held fixed except for the explicit change in 7.4.4. Subsequent differences
in reduplication between alternatives are outside this stage.
-/

inductive NiRoot where
  | drink | stand | smell | vrt | mrj | krt | vrdh
  deriving DecidableEq, Repr

def NiRoot.base : NiRoot → Base
  | .drink => ⟨["p"], .aa, ["y"]⟩
  | .stand => ⟨["s", "th"], .aa, ["p"]⟩
  | .smell => ⟨["gh", "r"], .aa, ["p"]⟩
  | .vrt => ⟨["v"], .vocalR, ["t"]⟩
  | .mrj => ⟨["m"], .vocalR, ["j"]⟩
  | .krt => ⟨["k"], .longR, ["t"]⟩
  | .vrdh => ⟨["v"], .vocalR, ["dh"]⟩

def NiRoot.competitor : NiRoot → Sounds
  | .mrj => ["ā", "r"]
  | .krt => ["i", "r"]
  | _ => ["a", "r"]

/-- The two booleans distinguish the presence of ṇi and of the following caṅ. -/
def causative (ni cang vedic : Bool) (x : NiRoot) (copyOnset : Sounds)
    (v : Vowel) : List Sounds :=
  let copy := copyOnset ++ [v.sound]
  let b := x.base
  if ni && cang then
    match x with
    | .drink => [(copyOnset ++ ["ī"]) ++ b.replace []]
    | .stand => [copy ++ b.replace ["i"]]
    | .smell => [copy ++ b.replace ["i"], copy ++ b.replace ["a"]]
    | _ =>
      let short := copy ++ b.replace ["ṛ"]
      if vedic then [short] else [short, copy ++ b.replace x.competitor]
  else [copy ++ b.sounds]

theorem causative_outside (ni cang vedic : Bool) (x : NiRoot) (cs : Sounds)
    (v : Vowel) (h : ni = false ∨ cang = false) :
    causative ni cang vedic x cs v = [(cs ++ [v.sound]) ++ x.base.sounds] := by
  rcases h with h | h <;> simp [causative, h]

-- coverage: 7.4.4 | drink_both_edits | In the ni-cang frame delete the vowel of pay with long a and set the copy vowel to long i.
theorem drink_both_edits (vedic : Bool) (v : Vowel) :
    causative true true vedic .drink ["p"] v = [["p","ī","p","y"]] := by
  rfl

-- coverage: 7.4.5 | stand_only_upadha | In the ni-cang frame change the penultimate vowel of sthap to i and preserve the given copy.
theorem stand_only_upadha (vedic : Bool) (cs : Sounds) (v : Vowel) :
    causative true true vedic .stand cs v =
      [(cs ++ [v.sound]) ++ ["s","th","i","p"]] := by
  rfl

-- coverage: 7.4.6 | smell_two_outputs | In the ni-cang frame permit i or the default short a in the ghrā base.
theorem smell_two_outputs (vedic : Bool) (out : Sounds) :
    out ∈ causative true true vedic .smell ["j"] .i ↔
    out = ["j","i","gh","r","i","p"] ∨ out = ["j","i","gh","r","a","p"] := by
  simp [causative, NiRoot.base, Base.replace, Vowel.sound]

def isR : Vowel → Bool
  | .vocalR | .longR => true
  | _ => false

-- coverage: 7.4.7 | optional_r | Four non-Vedic ni-cang bases admit short vocalic r beside the independently specified ir, ar or ār grade.
theorem optional_r (x : NiRoot) (h : isR x.base.vowel = true)
    (cs : Sounds) (v : Vowel) :
    causative true true false x cs v =
      [(cs ++ [v.sound]) ++ x.base.replace ["ṛ"],
       (cs ++ [v.sound]) ++ x.base.replace x.competitor] ∧
      x.base.replace ["ṛ"] ≠ x.base.replace x.competitor := by
  cases x <;> first | contradiction | exact ⟨rfl, by decide⟩

-- coverage: 7.4.8 | vedic_r | In Vedic ni-cang the same four bases have only short vocalic r, excluding the competing grade.
theorem vedic_r (x : NiRoot) (h : isR x.base.vowel = true)
    (cs : Sounds) (v : Vowel) :
    causative true true true x cs v = [(cs ++ [v.sound]) ++ x.base.replace ["ṛ"]] ∧
    (cs ++ [v.sound]) ++ x.base.replace x.competitor ∉
      causative true true true x cs v := by
  have hn := (optional_r x h cs v).2
  have he : causative true true true x cs v =
      [(cs ++ [v.sound]) ++ x.base.replace ["ṛ"]] := by
    cases x <;> first | contradiction | rfl
  exact ⟨he, by simp [he, Ne.symm hn]⟩

example : (causative true true true .vrdh ["v"] .ii).map String.join =
    ["vīvṛdh"] := by decide

/-! ## 7.4.9–12. Weak perfect

Only direct liṭ in a non-vṛddhi environment is treated. Take deṅ in the
protective sense, and ṛcch after insertion of c. For 7.4.11 follow the
explicit guṇa reading in Laghu-Siddhāntakaumudī 617 and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.11.htm .
The digitized Kāśikā there has an inconsistent negative in its first line.
The result precedes glide substitution and junction with the ending.
-/

def arGrade : Sounds := ["a","r"]

def shortAllowed (cs : Sounds) : Bool :=
  cs == ["ś"] || cs == ["d"] || cs == ["p"]

def perfectGrades (b : Base) : List Sounds :=
  match b.vowel, b.coda with
  | .vocalR, [] =>
    match b.onset with
    | [_] => [b.sounds]
    | _ => [b.replace arGrade]
  | .vocalR, ["c", "ch"] =>
    if b.onset.isEmpty then [b.replace arGrade] else [b.sounds]
  | .longR, [] =>
    if shortAllowed b.onset then [b.replace ["ṛ"], b.replace arGrade]
    else [b.replace arGrade]
  | _, _ => [b.sounds]

def perfect (weakLit : Bool) (copy : Sounds) (b : Base) : List Sounds :=
  if weakLit then
    if b.vowel == .e && b.onset == ["d"] && b.coda.isEmpty then
      [["d","i","g","i"]]
    else (perfectGrades b).map (copy ++ ·)
  else [copy ++ b.sounds]

-- coverage: 7.4.9 | protective_perfect | Direct weak perfect of deṅ replaces the whole copied base with digi, excluding day.
theorem protective_perfect (copy : Sounds) :
    perfect true copy ⟨["d"],.e,[]⟩ = [["d","i","g","i"]] ∧
    perfect true copy ⟨["d"],.a,["y"]⟩ = [copy ++ ["d","a","y"]] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.4.10 | cluster_perfect | In weak lit a consonant cluster licenses ar for final short vocalic r, a singleton onset does not.
theorem cluster_perfect (c d : String) (cs copy : Sounds) :
    perfect true copy ⟨c::d::cs,.vocalR,[]⟩ = [copy ++ ((c::d::cs) ++ ["a","r"])] ∧
    perfect true copy ⟨[c],.vocalR,[]⟩ = [copy ++ [c,"ṛ"]] := by
  simp [perfect, perfectGrades, Base.sounds, Base.replace, arGrade, Vowel.sound]

-- coverage: 7.4.11 | perfect_r_extension | Weak lit guṇa for the bare ṛ and ṛcch roots and final ṝ outside the three optional roots.
theorem perfect_r_extension (cs copy : Sounds) (h : shortAllowed cs = false) :
    perfect true copy ⟨[],.vocalR,[]⟩ = [copy ++ ["a","r"]] ∧
    perfect true copy ⟨[],.vocalR,["c","ch"]⟩ = [copy ++ ["a","r","c","ch"]] ∧
    perfect true copy ⟨cs,.longR,[]⟩ = [copy ++ (cs ++ ["a","r"])] := by
  simp [perfect, perfectGrades, h, Base.replace, arGrade]

-- coverage: 7.4.12 | short_perfect_iff | Among final ṝ bases only śṝ, dṝ and pṝ have short ṛ as a second possibility in weak lit.
theorem short_perfect_iff (cs copy : Sounds) :
    perfect true copy ⟨cs,.longR,[]⟩ =
      [copy ++ (cs ++ ["ṛ"]), copy ++ (cs ++ ["a","r"])] ↔
      cs = ["ś"] ∨ cs = ["d"] ∨ cs = ["p"] := by
  simp [perfect, perfectGrades, Base.replace, arGrade, shortAllowed, or_assoc]
  split <;> simp_all

example : (perfect true ["s","a"] ⟨["s","m"], .vocalR, []⟩).map String.join =
    ["sasmar"] := by decide

example : perfect false [] ⟨["s","m"], .vocalR, []⟩ = [["s","m","ṛ"]] := by decide

/-! ## 7.4.13–15. The ka suffixes

The context is restricted to the taddhita ka and kan and compound-final kap.
An ā arising from the feminine suffix āp has separate morphological status.
Only the final vowel is edited. Subsequent treatment of the suffix is omitted.
-/

inductive Ending where
  | stem (v : Vowel)
  | ap
  deriving DecidableEq, Repr

def Ending.vowel : Ending → Vowel
  | .stem v => v
  | .ap => .aa

def shortAn : Vowel → Vowel
  | .aa => .a | .ii => .i | .uu => .u | v => v

inductive KAffix where
  | ka | kan | kap
  deriving DecidableEq, Repr

def beforeK (e : Ending) (k : KAffix) : List Vowel :=
  let v := e.vowel
  match k, e with
  | .kap, .ap => [v, shortAn v]
  | .kap, _ => [v]
  | _, _ => [shortAn v]

def kForms (left : Sounds) (e : Ending) (k : KAffix) : List Sounds :=
  (beforeK e k).map fun v => left ++ [v.sound,"k","a"]

-- coverage: 7.4.13 | ka_exact_domain | For ka and kan exactly ā, ī and ū shorten among modeled vowels.
theorem ka_exact_domain (e : Ending) (k : KAffix) (h : k ≠ .kap) :
    beforeK e k = [shortAn e.vowel] ∧
    (beforeK e k ≠ [e.vowel] ↔ e.vowel = .aa ∨ e.vowel = .ii ∨ e.vowel = .uu) := by
  cases k <;> first | contradiction | skip
  all_goals
    cases e with
    | ap => decide
    | stem v => cases v <;> decide

-- coverage: 7.4.14 | kap_preserves | Kap blocks shortening of every modeled stem vowel outside the āp exception.
theorem kap_preserves (v : Vowel) (left : Sounds) :
    kForms left (.stem v) .kap = [left ++ [v.sound,"k","a"]] := by
  rfl

-- coverage: 7.4.15 | ap_options | Before kap an āp ending alone admits both long and short a, unlike lexical ā.
theorem ap_options (left : Sounds) :
    kForms left .ap .kap = [left ++ ["ā","k","a"], left ++ ["a","k","a"]] ∧
    left ++ ["a","k","a"] ∉ kForms left (.stem .aa) .kap := by
  constructor
  · rfl
  · simp [kap_preserves, Vowel.sound]

example : kForms ["n"] (.stem .au) .ka = [["n","au","k","a"]] := by decide

/-! ## 7.4.16–20. Before aṅ

Read as as the throwing verb asu, śvi as the root of śvayati and vac as
the speaking verb. The placement of thuk, pum and um follows their markers.
See also Bālamanoramā on 7.4.17–18 and Tattvabodhinī on 7.4.19.
In particular the output for vac still has adjacent a and u, prior to guṇa.
-/

def beforeAng (ang : Bool) (b : Base) : Sounds :=
  if ang then
    match b.vowel, b.coda, b.onset with
    | .vocalR, [], _ | .longR, [], _ | .vocalR, ["ś"], ["d"] => b.replace arGrade
    | .a, ["s"], [] => b.insert .kit "th"
    | .i, [], ["ś","v"] => b.replace ["a"]
    | .a, ["t"], ["p"] => b.insert .mit "p"
    | .a, ["c"], ["v"] => b.insert .mit "u"
    | _, _, _ => b.sounds
  else b.sounds

theorem no_ang_no_edit (b : Base) : beforeAng false b = b.sounds := rfl

-- coverage: 7.4.16 | ang_grade | Before aṅ grade final ṛ or ṝ and the internal ṛ of dṛś, contrasting an internal ṛ in vṛt.
theorem ang_grade (cs : Sounds) (v : Vowel) (h : isR v = true) :
    beforeAng true ⟨cs,v,[]⟩ = cs ++ ["a","r"] ∧
    beforeAng true ⟨["d"],.vocalR,["ś"]⟩ = ["d","a","r","ś"] ∧
    beforeAng true ⟨["v"],.vocalR,["t"]⟩ = ["v","ṛ","t"] := by
  cases v <;> first | contradiction | simp [beforeAng, arGrade, Base.replace, Base.sounds, Vowel.sound]

-- coverage: 7.4.17 | ang_thuk | The th of thuk follows the final s of the throwing root as only under aṅ.
theorem ang_thuk (ang : Bool) :
    beforeAng ang ⟨[],.a,["s"]⟩ = ["a","s","th"] ↔ ang = true := by
  cases ang <;> decide

-- coverage: 7.4.18 | ang_shvi | Only under aṅ does śvi end in a at this stage, before the two a vowels coalesce.
theorem ang_shvi (ang : Bool) :
    beforeAng ang ⟨["ś","v"],.i,[]⟩ = ["ś","v","a"] ↔ ang = true := by
  cases ang <;> decide

-- coverage: 7.4.19 | ang_pum | Pum inserts p after the last vowel of pat and before t, contrasting absence of aṅ.
theorem ang_pum (ang : Bool) :
    beforeAng ang ⟨["p"],.a,["t"]⟩ = ["p","a","p","t"] ↔ ang = true := by
  cases ang <;> decide

-- coverage: 7.4.20 | ang_um | Um inserts u between the vowel and final c of vac under aṅ, prior to contraction.
theorem ang_um (ang : Bool) :
    beforeAng ang ⟨["v"],.a,["c"]⟩ = ["v","a","u","c"] ↔ ang = true := by
  cases ang <;> decide

/-! ## 7.4.21–23. Shared affix tests for śīṅ and ūh

The y-initial kit/ṅit case takes precedence over general sārvadhātuka
guṇa in this fragment. For ūh restrict preverbs to sam and abhi, where
the initial ū remains available to shorten. In particular this does not
treat the prefix ā with its separate coalescence noted under 7.4.23.
-/

inductive Marker where
  | kit | ngit | other
  deriving DecidableEq, Repr

inductive Preverb where
  | absent | sam | abhi
  deriving DecidableEq, Repr

structure Following where
  form : Sounds
  marker : Marker
  sarva : Bool

def markedY (f : Following) : Bool :=
  f.form.head? == some "y" && (f.marker == .kit || f.marker == .ngit)

def shing : Base := ⟨["ś"],.ii,[]⟩
def uh : Base := ⟨[],.uu,["h"]⟩

def beforeSuffix (p : Preverb) (b : Base) (f : Following) : Sounds :=
  if b = shing then
    if markedY f then b.replace ["a","y"]
    else if f.sarva then b.replace ["e"] else b.sounds
  else if b = uh ∧ p ≠ .absent ∧ markedY f = true then b.replace ["u"]
  else b.sounds

-- coverage: 7.4.21 | shing_grade_iff | In this fragment śīṅ becomes śe precisely for sārvadhātuka outside the marked y exception.
theorem shing_grade_iff (p : Preverb) (f : Following) :
    beforeSuffix p shing f = ["ś","e"] ↔ f.sarva = true ∧ markedY f = false := by
  unfold beforeSuffix
  cases hm : markedY f <;> cases hs : f.sarva <;>
    simp [hm, hs, shing, Base.replace, Base.sounds, Vowel.sound]

-- coverage: 7.4.22 | shing_ay_iff | Śīṅ gives śay exactly before y-initial kit or ṅit affixes even without sārvadhātuka.
theorem shing_ay_iff (p : Preverb) (f : Following) :
    beforeSuffix p shing f = ["ś","a","y"] ↔
    f.form.head? = some "y" ∧ (f.marker = .kit ∨ f.marker = .ngit) := by
  have he : beforeSuffix p shing f = ["ś","a","y"] ↔ markedY f = true := by
    unfold beforeSuffix
    cases hm : markedY f <;> cases hs : f.sarva <;>
      simp [hm, hs, shing, Base.replace, Base.sounds, Vowel.sound]
  simpa [markedY] using he

-- coverage: 7.4.23 | uh_short_iff | With sam, abhi or no prefix, ūh shortens precisely with a preverb and y-initial kit or ṅit.
theorem uh_short_iff (p : Preverb) (f : Following) :
    beforeSuffix p uh f = ["u","h"] ↔
    p ≠ .absent ∧ f.form.head? = some "y" ∧ (f.marker = .kit ∨ f.marker = .ngit) := by
  have hn : uh ≠ shing := by decide
  simp only [beforeSuffix, if_neg hn, and_iff_right rfl]
  split <;> simp_all [markedY, uh, Base.replace, Base.sounds, Vowel.sound]

example : beforeSuffix .absent shing ⟨["t","e"],.ngit,true⟩ = ["ś","e"] := by decide
example : beforeSuffix .absent shing ⟨["y","a"],.kit,true⟩ = ["ś","a","y"] := by decide
example : beforeSuffix .sam uh ⟨["y","a"],.kit,true⟩ = ["u","h"] := by decide
example : beforeSuffix .absent uh ⟨["y","a"],.kit,true⟩ = ["ū","h"] := by decide
example : beforeSuffix .sam uh ⟨["y","a"],.other,false⟩ = ["ū","h"] := by decide
example : beforeSuffix .sam ⟨[],.ii,["h"]⟩ ⟨["y","a"],.kit,true⟩ = ["ī","h"] := by decide

end Panini.Batch.B177
