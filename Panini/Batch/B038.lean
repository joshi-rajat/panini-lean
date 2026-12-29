import Std

/-!
# Aṣṭādhyāyī 3.1.122–141 • selected kṛtya and agent stems

The sūtras are from the pinned ashtadhyayi-com text (1ad4bfdf), 3.1.122–141.
The readings, pairs of examples and restrictions follow the Kāśikāvṛtti
ad loc. <https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/प्रथमः_पादः>.
Also compare Kāśikā and Nyāsa on 3.1.129, .134, .138 and .140 at
<https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.129.htm>
and the discussion of 3.1.139 at <https://avg-sanskrit.org/sutras/3-1-139.html>.

Strings are SLP1 after removal of root markers, with one preverb at most
("" means bare). E.g. f = ṛ, F = ṝ, S = ś, z = ṣ, R = ṇ, D = dh.
Each root spelling denotes the particular lexeme in the examples, e.g.
drinking pā. Results are unaccented stems. The helpers implement just the
grade changes, allomorphs and joins needed here, without a general treatment
of guṇa, sandhi, gender, inflection, or competition with rules elsewhere.
An empty list or none means no contribution from the modeled branch.
-/

namespace Panini.Batch.B038

/-! ## A small shared operation on the penultimate sound -/

def changePenult (f : Char → Char) (s : String) : String :=
  match s.toList.reverse with
  | last :: pen :: rest => String.mk ((last :: f pen :: rest).reverse)
  | _ => s

theorem penult_preserves_frame (f : Char → Char) (onset : List Char) (x y : Char) :
    changePenult f (String.mk (onset ++ [x,y])) =
      String.mk (onset ++ [f x,y]) := by
  simp [changePenult]

def lengthenA (s : String) : String :=
  changePenult (fun c => if c = 'a' then 'A' else c) s

def noFinal (s : String) : String := String.mk ((s.toList.reverse.drop 1).reverse)

/-- The two grades of vas are available with amā as a temporal locus. -/
def moonNames (upapada root : String) (temporal : Bool) : List String :=
  if upapada = "amA" ∧ root = "vas" ∧ temporal = true then
    [root, lengthenA root].map fun r => upapada ++ r ++ "yA"
  else []

-- coverage: 3.1.122 | moonNames_iff | Both feminine grades of amaa plus vas precisely in the temporal branch.
theorem moonNames_iff (u r : String) (t : Bool) :
    moonNames u r t = ["amAvasyA", "amAvAsyA"] ↔
      u = "amA" ∧ r = "vas" ∧ t = true := by
  unfold moonNames
  split
  · next h => obtain ⟨rfl,rfl,rfl⟩ := h; decide
  · next h => simp [h]

/-! ## The productive ya contrast

The model compares yat (3.1.97–98) and ṇyat on the indicated root endings.
Other exceptions, including separate kyap options, are outside this comparison.
The labial filter encodes the short-a condition of 3.1.98. The special lexical
branch has precedence even when no necessity is expressed.
-/

inductive Ya where
  | yat | nyat | kyap
  deriving DecidableEq, Repr

def exceptionalYa (p r : String) : Bool :=
  (p == "A" && r == "su") || ["yu", "vap", "rap", "lap", "trap", "cam"].contains r

def hal (c : Char) : Bool := "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c

def yaEnding (needed : Bool) (rev : List Char) : Option Ya :=
  match rev with
  | [] => none
  | c :: rest =>
    if "fF".toList.contains c then some .nyat
    else if "uU".toList.contains c then some (if needed then .nyat else .yat)
    else if hal c then
      some (if "pPbBm".toList.contains c && rest.head? == some 'a' then .yat else .nyat)
    else none

def yaChoice (p r : String) (needed : Bool) : Option Ya :=
  if exceptionalYa p r then some .nyat else yaEnding needed r.toList.reverse

/-- Productive and Vedic selections share the same grade calculation.
The exceptional āy of nī and ci is handled separately below. -/
def yaBase (r : String) (aff : Ya) : String :=
  if aff = .kyap then r else
  match r.toList.reverse.head? with
  | some 'u' | some 'U' => noFinal r ++ (if aff = .nyat then "Av" else "av")
  | some 'f' | some 'F' => noFinal r ++ (if aff = .nyat then "Ar" else "ar")
  | some 'c' => if aff = .nyat then noFinal (lengthenA r) ++ "k" else r
  | _ => if aff = .nyat then lengthenA r else r

def yaStem (p r : String) (needed : Bool) : Option String :=
  (yaChoice p r needed).map fun aff => p ++ yaBase r aff ++ "ya"

-- coverage: 3.1.124 | rFinal_nyat | Any r-vowel final root gets the nyat option in the yat versus nyat comparison.
theorem rFinal_nyat (p : String) (xs : List Char) (c : Char) (needed : Bool)
    (h : c = 'f' ∨ c = 'F') :
    yaChoice p (String.mk (xs ++ [c])) needed = some .nyat := by
  unfold yaChoice
  split
  · rfl
  · rcases h with rfl | rfl <;> simp <;> rfl

theorem consonant_nyat (p : String) (xs : List Char) (c : Char) (needed : Bool)
    (hc : hal c = true)
    (hlab : "pPbBm".toList.contains c = false) :
    yaChoice p (String.mk (xs ++ [c])) needed = some .nyat := by
  unfold yaChoice
  split
  · rfl
  · have hu : c ≠ 'u' ∧ c ≠ 'U' := by
      constructor <;> intro h <;> subst c <;> revert hc <;> decide
    simp at hlab
    simp [yaEnding, hc, hu, hlab]

theorem grade_and_velar (needed : Bool) :
    ["kf","hf","Df","vac","pac"].map (fun r => yaStem "" r needed) =
      [some "kArya",some "hArya",some "DArya",some "vAkya",some "pAkya"] := by
  cases needed <;> decide

-- coverage: 3.1.125 | necessity_switch | For u or long u, necessity switches yat to nyat outside the lexical overrides.
theorem necessity_switch (p r : String) (xs : List Char) (c : Char) (needed : Bool)
    (h : r.toList.reverse = c :: xs) (u : c = 'u' ∨ c = 'U')
    (plain : exceptionalYa p r = false) :
    yaChoice p r needed = some (if needed then .nyat else .yat) := by
  simp only [yaChoice, plain, Bool.false_eq_true, if_false, h]
  rcases u with rfl | rfl <;> rfl

theorem lu_contrast :
    yaStem "" "lU" true = some "lAvya" ∧ yaStem "" "lU" false = some "lavya" := by
  decide

/-- In the entire two-affix comparison, including roots on which the model
is silent, changing only necessity is detectable exactly in this environment. -/
theorem necessity_observable (p r : String) :
    yaChoice p r false ≠ yaChoice p r true ↔
      exceptionalYa p r = false ∧
      (r.toList.reverse.head? = some 'u' ∨ r.toList.reverse.head? = some 'U') := by
  unfold yaChoice
  cases exceptionalYa p r with
  | true => simp
  | false =>
    cases r.toList.reverse with
    | nil => decide
    | cons c cs =>
      by_cases h : c = 'u' ∨ c = 'U'
      · rcases h with rfl | rfl <;> simp [yaEnding]
      · simp [yaEnding, h]

-- coverage: 3.1.126 | exceptional_grades | Seven named roots override yat even without necessity, including the aa restriction on su.
theorem exceptional_grades :
    yaStem "A" "su" false = some "AsAvya" ∧ yaChoice "" "su" false = some .yat ∧
    ["yu","vap","rap","lap","trap"].map (fun r => yaStem "" r false) =
      [some "yAvya",some "vApya",some "rApya",some "lApya",some "trApya"] ∧
    yaStem "A" "cam" false = some "AcAmya" ∧ yaChoice "" "tap" false = some .yat := by
  decide

/-! ## The competing forms of nī

This selects a reading, not a union over readings. In the Vedic example
slot the two specified preverbs license kyap. For the lexical ṇyat forms
of nī the root has āy. Other readings use ordinary e before ya. The two
uses of asaṃmati are represented by lack of esteem and by detachment.
The offering is the conventional curds and milk preparation, not any havis.
-/

inductive Reading where
  | plain | vedic | southernFire (fromGarhapatya keptBurning : Bool)
  | esteemed (yes : Bool) | detached | curdsAndMilk
  deriving DecidableEq, Repr

def leadYa (p : String) (sense : Reading) : Ya :=
  match sense with
  | .vedic => if p = "pra" ∨ p = "ud" then .kyap else .yat
  | .southernFire true false => if p = "A" then .nyat else .yat
  | .esteemed false | .detached => if p = "pra" then .nyat else .yat
  | .curdsAndMilk => if p = "sam" then .nyat else .yat
  | _ => .yat

/-- nī is fixed. The onset incorporates the prefix junction, and the stem
vowel depends on both the selected affix and register. -/
def lead (p : String) (sense : Reading) : String :=
  let aff := leadYa p sense
  let onset :=
    if p = "pra" then "praR" else if p = "ud" then "unn"
    else if p = "sam" then (if aff = .nyat then "sAnn" else "sann")
    else p ++ "n"
  let grade := match aff with
    | .kyap => "I"
    | .nyat => "Ay"
    | .yat => "e"
  onset ++ grade ++ "ya"

-- coverage: 3.1.123 | vedic_lead | In the Vedic slot pra and ud plus nii retain long ii before ya.
theorem vedic_lead :
    ["pra","ud","A"].map (fun p => lead p .vedic) = ["praRIya","unnIya","Aneya"] ∧
    ["pra","ud"].map (fun p => lead p .plain) = ["praReya","unneya"] := by
  decide

theorem vedic_control (p : String) (hp : p ≠ "pra") (hu : p ≠ "ud") :
    lead p .vedic = lead p .plain := by
  simp [lead, leadYa, hp, hu]

/-- More 3.1.123 examples. Only the specifically Vedic licensing route
is tested here. A stem may also be licensed independently, e.g. by 3.1.125.
The stṛ and deva + yaj examples are feminine. The hu analysis of devahūya
follows one of the two analyses given by the Kāśikā. -/
def vedicSpecial (vedic : Bool) (upapada r : String) : Option String :=
  if !vedic then none else
  if upapada = "" ∧ ["mf","stf","Dvf"].contains r then
    some (yaBase r .yat ++ (if r = "stf" then "yA" else "ya"))
  else if upapada = "" ∧ (r = "BU" ∨ r = "stu") then some (yaBase r .nyat ++ "ya")
  else if upapada = "deva" ∧ r = "hu" then
    some (upapada ++ yaBase (noFinal r ++ "U") .kyap ++ "ya")
  else if upapada = "deva" ∧ r = "yaj" then some (upapada ++ yaBase r .yat ++ "yA")
  else if upapada = "brahma" ∧ r = "vad" then some (upapada ++ yaBase r .nyat ++ "ya")
  else none

theorem nonVedic_exclusion (u r : String) : vedicSpecial false u r = none := by rfl

theorem vedic_grades :
    ["mf","stf","Dvf","BU","stu"].map (vedicSpecial true "") =
      [some "marya",some "staryA",some "Dvarya",some "BAvya",some "stAvya"] ∧
    vedicSpecial true "deva" "hu" = some "devahUya" ∧
    vedicSpecial true "deva" "yaj" = some "devayajyA" ∧
    vedicSpecial true "brahma" "vad" = some "brahmavAdya" ∧
    vedicSpecial true "deva" "vad" = none ∧ vedicSpecial true "" "hu" = none := by
  decide

-- coverage: 3.1.127 | fire_origin | Anayya requires the southern fire brought from garhapatya and not kept continuously.
theorem fire_origin (fromHouse continuous : Bool) :
    lead "A" (.southernFire fromHouse continuous) = "AnAyya" ↔
      fromHouse = true ∧ continuous = false := by
  cases fromHouse <;> cases continuous <;> decide

-- coverage: 3.1.128 | esteem_grade | Pra plus nii with disesteem or detachment is contrasted with the approved reading.
theorem esteem_grade (b : Bool) :
    lead "pra" (.esteemed b) = (if b then "praReya" else "praRAyya") ∧
      lead "pra" .detached = "praRAyya" ∧ lead "ud" (.esteemed b) = "unneya" := by
  cases b <;> decide

/-! ## 3.1.129–132 • special names

Keep the upapada separate from the preverb. The two technical referents
of 3.1.129 are narrow lexical readings. The four forms in that rule are
paired in order, not freely interchangeable. As in the Kāśikā, 3.1.132
distinguishes the fire from the action of piling it up.
-/

inductive Referent where
  | measure | milkOffering | dwelling | insertedKindlingVerse
  | sacrifice | fire | piling | ordinary
  deriving DecidableEq, Repr

inductive Companion where
  | absent | instrumental (word : String) | object (word : String)
  deriving DecidableEq, Repr

def insertY (base : String) (feminine : Bool := false) : String :=
  base ++ "y" ++ (if feminine then "yA" else "ya")

def pileName (p : String) (u : Companion) (meaning : Referent) : Option String :=
  let onset := if p = "sam" then "saY" else p
  match u, meaning with
  | .absent, .dwelling => if p = "ni" then some (insertY (onset ++ "kA")) else none
  | .absent, .sacrifice => if p = "sam" then some (insertY (onset ++ "cA")) else none
  | .absent, .fire =>
      if p = "pari" ∨ p = "upa" then some (insertY (onset ++ "cA"))
      else if p = "" then some ("ci" ++ "t" ++ "ya") else none
  | .object w, .piling =>
      if w = "agni" ∧ p = "" then some (w ++ "ci" ++ "t" ++ "yA") else none
  | _, _ => none

def nameStem (p r : String) (u : Companion) (meaning : Referent) : Option String :=
  if r = "ci" then pileName p u meaning else
  match u, meaning with
  | .absent, .measure =>
      if p = "" ∧ r = "mA" then some (insertY ("p" ++ String.mk (r.toList.drop 1))) else none
  | .absent, .milkOffering =>
      if p = "sam" ∧ r = "nI" then some (lead p .curdsAndMilk) else none
  | .absent, .insertedKindlingVerse =>
      if p = "" ∧ r = "DA" then some (insertY r true) else none
  | .instrumental w, .sacrifice =>
      if p = "" ∧ r = "pA" ∧ w = "kuRqa" then some (w ++ insertY r) else none
  | .absent, .fire =>
      if p = "sam" ∧ r = "vah" then some (p ++ "U" ++ String.mk (r.toList.drop 2) ++ "ya")
      else none
  | _, _ => none

-- coverage: 3.1.129 | paired_names | The four lexical bases accept their own readings and reject the other three.
theorem paired_names :
    let senses := [Referent.measure, .milkOffering, .dwelling, .insertedKindlingVerse]
    senses.map (nameStem "" "mA" .absent) = [some "pAyya",none,none,none] ∧
    senses.map (nameStem "sam" "nI" .absent) = [none,some "sAnnAyya",none,none] ∧
    senses.map (nameStem "ni" "ci" .absent) = [none,none,some "nikAyya",none] ∧
    senses.map (nameStem "" "DA" .absent) = [none,none,none,some "DAyyA"] := by
  decide

-- coverage: 3.1.130 | sacrifice_names | Instrumental kunda plus paa and sam plus ci are gated by the sacrifice reading.
theorem sacrifice_names (s : Referent) :
    nameStem "" "pA" (.instrumental "kuRqa") s =
      (if s = .sacrifice then some "kuRqapAyya" else none) ∧
    nameStem "sam" "ci" .absent s =
      (if s = .sacrifice then some "saYcAyya" else none) ∧
    nameStem "" "pA" (.object "kuRqa") s = none := by
  cases s <;> decide

-- coverage: 3.1.131 | fire_names | Pari and upa plus ci and sam plus vah require fire in this special name inventory.
theorem fire_names (s : Referent) :
    [nameStem "pari" "ci" .absent s, nameStem "upa" "ci" .absent s,
     nameStem "sam" "vah" .absent s] =
      (if s = .fire then [some "paricAyya",some "upacAyya",some "samUhya"]
       else [none,none,none]) := by
  cases s <;> decide

-- coverage: 3.1.132 | fire_and_action | Bare ci for the fire contrasts with agni as object in the action name.
theorem fire_and_action (s : Referent) :
    nameStem "" "ci" .absent s = (if s = .fire then some "citya" else none) ∧
    nameStem "" "ci" (.object "agni") s =
      (if s = .piling then some "agnicityA" else none) := by
  cases s <;> decide

/-! ## 3.1.133–134 • agent stems

The two general affixes are computed here for the short ṛ pattern of kṛ
and hṛ. The gaṇa model samples the three traditional lists, including the
causative and naming restrictions on the nandi example. The result with
ṇini is the stem in -in, before nominative inflection.
-/

def pairedAgent (r : String) : Option (String × String) :=
  match r.toList.reverse with
  | 'f' :: rev =>
    let onset := String.mk rev.reverse
    some (onset ++ "Ar" ++ "aka", onset ++ "ar" ++ "tf")
  | _ => none

-- coverage: 3.1.133 | agent_grades | The short vocalic r pattern produces both agent stems with different grades.
theorem agent_grades (xs : List Char) :
    pairedAgent (String.mk (xs ++ ['f'])) =
      some (String.mk xs ++ "Ar" ++ "aka", String.mk xs ++ "ar" ++ "tf") := by
  simp [pairedAgent]

theorem agent_pairs :
    pairedAgent "kf" = some ("kAraka","kartf") ∧
    pairedAgent "hf" = some ("hAraka","hartf") := by
  decide

inductive GroupAffix where
  | lyu | nini | ac
  deriving DecidableEq, Repr

def groupAffix (r : String) (causative asName : Bool) : Option GroupAffix :=
  if causative then
    if r = "nand" ∧ asName then some .lyu else none
  else if r = "grah" ∨ r = "sTA" then some .nini
  else if ["pac","vad","vap","cal"].contains r then some .ac
  else none

def groupStem (r : String) (causative asName : Bool) : Option String :=
  (groupAffix r causative asName).map fun aff =>
    match aff with
    | .lyu => r ++ "ana"
    | .nini => (if r.toList.getLast? = some 'A' then r ++ "y" else lengthenA r) ++ "in"
    | .ac => r ++ "a"

-- coverage: 3.1.134 | group_contrasts | Nandi as causative name, two grahi examples and two paca examples show the three suffix outcomes.
theorem group_contrasts (c n : Bool) :
    groupStem "nand" c n = (if c && n then some "nandana" else none) ∧
    ["grah","sTA","pac","vad"].map (fun r => groupStem r false n) =
      [some "grAhin",some "sTAyin",some "paca",some "vada"] := by
  cases c <;> cases n <;> decide

/-! ## 3.1.135–141 • competition among agents in -a

Different affixes leave different stems even though the surviving ending
is a. An optional provision returns two alternatives. This comparison
excludes the separate general pair in 3.1.133. We follow the Kāśikā's
prefixed reading of 3.1.137, with no proper-name supplements. For 3.1.138
the -i bases are already derived and udej-i is taken as a unit. For
3.1.140 we restrict the jval–kas range to the two illustrative roots.
śyā and ava + sā are presented after the substitution of ā.
-/

inductive Short where
  | ka | sha | na | ac
  deriving DecidableEq, Repr

def ikPenult (r : String) : Bool :=
  match r.toList.reverse with
  | _ :: v :: _ => "iIuUfFxX".toList.contains v
  | _ => false

def longA (r : String) : Bool := r.toList.getLast? == some 'A'

def regularShort (p r : String) : List Short :=
  if p ≠ "" ∧ longA r then [.ka]
  else if ikPenult r || ["jYA","prI","kF"].contains r then [.ka]
  else if longA r then [.na] else []

def prefixedSha (r : String) : Bool := ["pA","GrA","DmA","De","dfS"].contains r

def iBases : List String := ["DAri","pAri","vedi","udeji","ceti","sAti","sAhi"]

def bareSha (r : String) : Bool := ["lip","vid"].contains r || iBases.contains r

def explicitNa (p r : String) : Bool :=
  ["SyA","vyaD","lih","Sliz","Svas"].contains r ||
  (r == "sru" && (p == "A" || p == "sam")) ||
  (p == "ati" && r == "i") || (p == "ava" && (r == "sA" || r == "hf"))

/-- More specific provisions precede the productive ā and ik tests.
The two optional rules have different fallback affixes. -/
def shortChoices (p r : String) : List Short :=
  if explicitNa p r then [.na]
  else if p ≠ "" ∧ prefixedSha r then [.sha]
  else if p = "" ∧ bareSha r then [.sha]
  else if p = "" ∧ (r = "dA" ∨ r = "DA") then [.sha,.na]
  else if r = "jval" ∨ r = "cal" then
    if p = "" then [.na,.ac] else [.ac]
  else regularShort p r

def kaBase (r : String) : String :=
  if longA r then noFinal r
  else if r = "prI" then noFinal r ++ "iy"
  else if r = "kF" then noFinal r ++ "ir"
  else r

/-- Present-stem alternants in the śa branch. For dā and dhā reduplicate
with da and drop the final ā. For lip and vid insert the homorganic nasal. -/
def shaBase (r : String) : String :=
  if r = "dA" ∨ r = "DA" then "da" ++ noFinal r
  else if iBases.contains r then noFinal r ++ "ay"
  else match r with
    | "lip" => noFinal r ++ "mp"
    | "vid" => noFinal r ++ "nd"
    | "pA" => "pib"
    | "GrA" => "jiGr"
    | "DmA" => "Dam"
    | "De" => "Day"
    | "dfS" => "paSy"
    | _ => r

def naBase (r : String) : String :=
  if longA r then r ++ "y"
  else match r.toList.getLast? with
    | some 'u' => noFinal r ++ "Av"
    | some 'i' => noFinal r ++ "Ay"
    | some 'f' => noFinal r ++ "Ar"
    | _ => changePenult (fun c => if c = 'i' then 'e' else if c = 'a' then 'A' else c) r

def joinAgent (p b : String) : String :=
  let pre :=
    if p = "ud" ∧ b.toList.head? = some 'p' then "ut"
    else if p = "ud" ∧ b.toList.head? = some 'j' then "uj"
    else if p = "sam" ∧ b.toList.head? = some 's' then "saM"
    else if p = "ati" ∧ b.toList.head? = some 'A' then "aty"
    else p
  pre ++ b ++ "a"

def shortStems (p r : String) : List String :=
  (shortChoices p r).map fun aff => joinAgent p <|
    match aff with
    | .ka => kaBase r
    | .sha => shaBase r
    | .na => naBase r
    | .ac => r

-- coverage: 3.1.135 | ik_penult | The generic ka test reads precisely the penultimate sound, independently of the earlier sounds.
theorem ik_penult (xs : List Char) (v c : Char)
    (hv : "iIuUfFxX".toList.contains v = true) (p : String) :
    regularShort p (String.mk (xs ++ [v,c])) = [.ka] := by
  have hi : ikPenult (String.mk (xs ++ [v,c])) = true := by
    simp [ikPenult] at hv ⊢
    exact hv
  unfold regularShort
  split
  · rfl
  · simp [hi]

theorem ka_examples :
    ["buD","kfS","jYA","prI","kF"].map (shortStems "") =
      [["buDa"],["kfSa"],["jYa"],["priya"],["kira"]] ∧
    shortStems "vi" "kzip" = ["vikzipa"] ∧ shortStems "vi" "liK" = ["viliKa"] ∧
    ikPenult "pac" = false := by
  decide

-- coverage: 3.1.136 | prefixed_longA | For arbitrary prefixed long aa roots the generic ka branch removes final aa.
theorem prefixed_longA (xs : List Char) (p : String) (hp : p ≠ "") :
    regularShort p (String.mk (xs ++ ['A'])) = [.ka] ∧
    kaBase (String.mk (xs ++ ['A'])) = String.mk xs := by
  simp [regularShort, longA, hp, kaBase, noFinal]

theorem prefixed_stha :
    shortStems "pra" "sTA" = ["prasTa"] ∧ shortStems "" "sTA" = ["sTAya"] := by
  decide

-- coverage: 3.1.137 | prefixed_present | Vi and ud yield the five present-stem alternants, overriding regular ka.
theorem prefixed_present :
    let roots := ["pA","GrA","DmA","De","dfS"]
    roots.map (shortStems "vi") =
      [["vipiba"],["vijiGra"],["viDama"],["viDaya"],["vipaSya"]] ∧
    roots.map (shortStems "ud") =
      [["utpiba"],["ujjiGra"],["udDama"],["udDaya"],["utpaSya"]] ∧
    shortChoices "" "pA" ≠ [.sha] ∧ regularShort "vi" "dfS" = [.ka] := by
  decide

-- coverage: 3.1.138 | bare_present | Bare lip and vid insert a nasal, pra blocks it, and seven derived i stems give aya.
theorem bare_present :
    shortStems "" "lip" = ["limpa"] ∧ shortStems "pra" "lip" = ["pralipa"] ∧
    shortStems "" "vid" = ["vinda"] ∧ shortStems "pra" "vid" = ["pravida"] ∧
    iBases.map (shortStems "") =
      [["DAraya"],["pAraya"],["vedaya"],["udejaya"],["cetaya"],["sAtaya"],["sAhaya"]] := by
  decide

-- coverage: 3.1.139 | optional_reduplication | Bare daa and dhaa alternate reduplication with na, while pra retains only ka.
theorem optional_reduplication :
    shortStems "" "dA" = ["dada","dAya"] ∧ shortStems "" "DA" = ["daDa","DAya"] ∧
    shortStems "pra" "dA" = ["prada"] ∧ shortStems "pra" "DA" = ["praDa"] := by
  decide

-- coverage: 3.1.140 | optional_grade | Bare jval and cal permit long and short a, while pra excludes the long grade.
theorem optional_grade :
    shortStems "" "jval" = ["jvAla","jvala"] ∧ shortStems "" "cal" = ["cAla","cala"] ∧
    shortStems "pra" "jval" = ["prajvala"] ∧ shortStems "pra" "cal" = ["pracala"] := by
  decide

/-- Exhaustiveness for the two optional provisions in this restricted
comparison. Even for arbitrary string inputs a preverb excludes an alternation.
This concerns only the four short affixes, not the general 3.1.133 pair. -/
theorem two_short_stems_iff (p r : String) :
    (shortStems p r).length = 2 ↔
      p = "" ∧ ((r = "dA" ∨ r = "DA") ∨ (r = "jval" ∨ r = "cal")) := by
  simp only [shortStems, List.length_map]
  constructor
  · intro h
    unfold shortChoices at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · next g => exact ⟨g.1, Or.inl g.2⟩
    split at h
    · next g =>
        split at h
        · next e => exact ⟨e, Or.inr g⟩
        · contradiction
    · unfold regularShort at h
      repeat' first | split at h | contradiction
  · rintro ⟨rfl, (rfl | rfl) | (rfl | rfl)⟩ <;> decide

-- coverage: 3.1.141 | sya_priority | Explicit shyaa retains na under every preverb, overriding prefixed aa-final ka.
theorem sya_priority (p : String) (hp : p ≠ "") :
    regularShort p "SyA" = [.ka] ∧ shortChoices p "SyA" = [.na] := by
  constructor
  · have e : longA "SyA" = true := by decide
    simp [regularShort, hp, e]
  · rfl

theorem na_examples :
    ["ava","prati"].map (fun p => shortStems p "SyA") = [["avaSyAya"],["pratiSyAya"]] ∧
    ["vyaD","lih","Sliz","Svas"].map (shortStems "") =
      [["vyADa"],["leha"],["Sleza"],["SvAsa"]] ∧
    shortStems "A" "sru" = ["AsrAva"] ∧ shortStems "sam" "sru" = ["saMsrAva"] ∧
    shortStems "ati" "i" = ["atyAya"] ∧ shortStems "ava" "sA" = ["avasAya"] ∧
    shortStems "ava" "hf" = ["avahAra"] := by
  decide

end Panini.Batch.B038
