import Std

/-!
# Aṅga operations in 6.4.20–39

Text and numbering follow
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
For the interpretations and contrasts see the Kāśikāvṛtti, ad 6.4.20–39,
also 6.4.15, 6.4.101 and 6.4.105, in
https://sa.wikisource.org/wiki/काशिकावृत्तिः/षष्टोध्यायः .
Compare the discussion of the common locus in
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.22/ .

These are local operations on already analysed forms. Strings use one character
per sound, with A I U for long vowels, S for ś, z for ṣ, C for ch, B for bh,
D for dh, T for th etc. The n of the upadhā is represented before assimilation
or anusvāra, hence e.g. ranj for rañj, danS for daṃś. Callers supply the
appropriate root, suffix and sense, with markers already analysed. No general
assignment of affixes, accent, augment insertion or subsequent sandhi is
attempted. Lists of possible outputs give deletion first in optional cases.
-/

namespace Panini.Batch.B152

inductive Mark where
  | kit | ngit | neither
  deriving DecidableEq, BEq, Repr

/-- `other` models further affixes by their first audible sound and effective
marker. `ktva` denotes aniṭ ktvā, `iKtva` its seṭ counterpart (1.2.18).
The two kti affixes have identical audible onsets but distinct identities.
Lyap inherits kit status from ktvā, cf. Vasu on 6.4.69 at
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.69/ . -/
inductive Suffix where
  | kvi | kta | ktva | iKtva | ktin | ktic | sap | ghan | man | cin | ang | hi | lyap
  | other (first : Char) (mark : Mark)
  deriving DecidableEq, BEq, Repr

def Suffix.kngit : Suffix → Bool
  | .kvi | .kta | .ktva | .ktin | .ktic | .ang | .hi | .lyap => true
  | .other _ tag => tag != .neither
  | _ => false

def Suffix.onset : Suffix → Option Char
  | .kvi => none
  | .kta | .ktva | .ktin | .ktic => some 't'
  | .sap | .ghan | .ang => some 'a'
  | .man => some 'm'
  | .cin | .iKtva => some 'i'
  | .hi => some 'h'
  | .lyap => some 'y'
  | .other x _ => some x

def jhal (x : Char) : Bool :=
  "kKgGcCjJwWqQtTdDpPbBSzsh".toList.contains x

def hal (x : Char) : Bool :=
  jhal x || "NYRnmylrv".toList.contains x

def Suffix.jhalKngit (s : Suffix) : Bool :=
  s.kngit && s.onset.any jhal

/-! ## 6.4.20–21

We take the kvi and jhal-initial k/ṅ-marked contexts. The nasal-initial
extension of 6.4.20 is outside this model. In 6.4.21 the input already
reflects any preceding vowel lengthening and uses bare ch.
-/

/-- In jvar and tvar the v precedes the upadhā. In sriv, av and mav it
follows the upadhā. The two sounds are replaced by a single ū. -/
def contract (w : String) (s : Suffix) : String :=
  if (s == .kvi || s.jhalKngit) && ["jvar", "tvar", "sriv", "av", "mav"].contains w then
    match w.toList.reverse with
    | 'r' :: 'a' :: 'v' :: xs => String.mk (xs.reverse ++ ['U', 'r'])
    | 'v' :: _ :: xs => String.mk (xs.reverse ++ ['U'])
    | _ => w
  else w

-- coverage: 6.4.20 | contract_five | Single ū for v plus adjacent upadhā in both orders in the five named roots before ktin.
theorem contract_five :
    ["jvar", "tvar", "sriv", "av", "mav"].map (fun w => contract w .ktin) =
      ["jUr", "tUr", "srU", "U", "mU"] ∧
    contract "jvar" .sap = "jvar" ∧ contract "div" .kta = "div" := by decide

def afterR (w : List Char) (s : Suffix) : List Char :=
  if s == .kvi || s.jhalKngit then
    match w.reverse with
    | 'C' :: 'r' :: xs | 'v' :: 'r' :: xs => xs.reverse ++ ['r']
    | _ => w
  else w

-- coverage: 6.4.21 | remove_after_r | Final ch or v after r is dropped before kta for arbitrary preceding material.
theorem remove_after_r (xs : List Char) :
    afterR (xs ++ ['r', 'C']) .kta = xs ++ ['r'] ∧
    afterR (xs ++ ['r', 'v']) .kta = xs ++ ['r'] := by
  have ht : Suffix.kta.jhalKngit = true := by decide
  simp [afterR, ht]

theorem after_r_boundaries :
    afterR "tUrv".toList .kvi = "tUr".toList ∧
    afterR "tUrv".toList (.other 't' .neither) = "tUrv".toList ∧
    afterR "div".toList .kta = "div".toList := by decide

/-! ## 6.4.23–33

6.4.23 is local to the class infix. The following rules instead locate
the penultimate n in the stem, with lexical extensions and prohibitions.
See also https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.24/ and
https://sanskritvidya.com/panini/6/4/27 .
-/

inductive NaSource where
  | snam | lexical

/-- Join at the right edge of na. Only morphologically introduced na
triggers loss of the n immediately after it. -/
def joinNa (origin : NaSource) (left right : List Char) : List Char :=
  left ++ ['n', 'a'] ++
    match origin, right with
    | .snam, 'n' :: rest => rest
    | _, _ => right

-- coverage: 6.4.23 | infix_n_only | Delete the following n after class infix śnam while preserving it after lexical na.
theorem infix_n_only (xs ys : List Char) :
    joinNa .snam xs ('n' :: ys) = xs ++ ['n','a'] ++ ys ∧
    joinNa .lexical xs ('n' :: ys) = xs ++ ['n','a'] ++ ('n' :: ys) := by
  exact ⟨rfl, rfl⟩

theorem infix_anj :
    joinNa .snam "a".toList "nj".toList = "anaj".toList ∧
    joinNa .snam "ru".toList "D".toList = "runaD".toList := by decide

inductive Choice where
  | keep | drop | both
  deriving DecidableEq, Repr

def Choice.outputs {α : Type} (old new : α) : Choice → List α
  | .keep => [old]
  | .drop => [new]
  | .both => [new, old]

/-- The structural test for a penultimate n is shared even by the
lexical rules. A vowel as the last phoneme prevents application. -/
def editN (w : List Char) (action : Choice) : List (List Char) :=
  match w.reverse with
  | last :: 'n' :: rest =>
    if hal last then action.outputs w (rest.reverse ++ [last]) else [w]
  | _ => [w]

theorem editN_local (xs : List Char) (last : Char) (action : Choice)
    (h : hal last = true) :
    editN (xs ++ ['n', last]) action =
      action.outputs (xs ++ ['n', last]) (xs ++ [last]) := by
  simp [editN, h]

/-- Every changed output, even under a lexical extension, has a witness
for both the position and the identity of the one segment lost. -/
theorem editN_sound (w out : List Char) (act : Choice) (hm : out ∈ editN w act)
    (changed : out ≠ w) :
    ∃ xs c, hal c = true ∧ w = xs ++ ['n', c] ∧ out = xs ++ [c] := by
  unfold editN at hm
  split at hm
  · rename_i c rest hr
    split at hm
    · rename_i hc
      refine ⟨rest.reverse, c, hc, ?_, ?_⟩
      · simpa using congrArg List.reverse hr
      · cases act <;> simp [Choice.outputs, changed] at hm <;> exact hm
    · simp [changed] at hm
  · simp [changed] at hm

/-- `ordinary` includes the non-speed sense of syand and non-worship
sense of añc. `location` distinguishes the adhikaraṇa use of ghañ. -/
inductive Sense where
  | ordinary | action | instrument | location | speed | worship
  deriving BEq, DecidableEq, Repr

/-- Lexically specified prefix, root and suffix combinations in 6.4.29.
`man` here is the Uṇādi suffix. -/
def listed (pre w : String) (s : Suffix) : Bool :=
  (s == .ghan &&
    ((pre == "ava" && w == "und") || (pre == "" && w == "inD") ||
     ((pre == "pra" || pre == "hima") && w == "SranT"))) ||
  (s == .man && pre == "" && w == "und")

def gerundChoice (w : String) : Choice :=
  if w.toList.getLast? == some 'j' || w == "nanS" then .both
  else if w == "skand" || w == "syand" then .keep
  else .drop

/-- Resolve the competing rules before executing the edit. The marker
`idit` belongs to the root in the Dhātupāṭha. For naś the input nanS
already has its nasal. Additional vārttika exceptions are excluded. -/
def nChoice (w : String) (s : Suffix) (sense : Sense) (pre : String) (idit : Bool) : Choice :=
  if sense == .worship && w == "anc" then .keep
  else if s == .sap && ["danS", "sanj", "svanj", "ranj"].contains w then .drop
  else if s == .ghan && w == "ranj" && (sense == .action || sense == .instrument) then .drop
  else if s == .ghan && w == "syand" && sense == .speed then .drop
  else if listed pre w s then .drop
  else if s == .cin && w == "Banj" then .both
  else if idit || !s.kngit then .keep
  else if s == .ktva then gerundChoice w
  else .drop

def stems (w : String) (s : Suffix) (sense : Sense := .ordinary)
    (pre : String := "") (idit : Bool := false) : List String :=
  (editN w.toList (nChoice w s sense pre idit)).map String.mk

-- coverage: 6.4.24 | regular_n_lopa | For arbitrary stems ending n plus hal, ordinary k or ṅ marked suffixes delete just n unless the root is idit.
theorem regular_n_lopa (xs : List Char) (last onset : Char) (tag : Mark) (idit : Bool)
    (h : hal last = true) :
    let w := String.mk (xs ++ ['n', last])
    stems w (.other onset tag) .ordinary "" idit =
      if idit || tag == .neither then [w] else [String.mk (xs ++ [last])] := by
  cases idit <;> cases tag <;>
    simp [stems, editN, h] <;> rfl

theorem regular_boundaries :
    stems "srans" .kta = ["sras"] ∧
    stems "Dvans" (.other 'y' .ngit) = ["Dvas"] ∧
    stems "nand" (.other 'y' .kit) (idit := true) = ["nand"] ∧
    stems "nI" (.other 'y' .kit) = ["nI"] ∧
    stems "nah" (.other 'y' .kit) = ["nah"] ∧
    stems "srans" (.other 'a' .neither) = ["srans"] := by decide

-- coverage: 6.4.25 | sap_three | Śap triggers n deletion for daṃś, sañj and svañj despite lacking the regular markers.
theorem sap_three :
    ["danS", "sanj", "svanj"].map (fun w => stems w .sap) =
      [["daS"], ["saj"], ["svaj"]] ∧
    stems "skand" .sap = ["skand"] := by decide

-- coverage: 6.4.26 | ranj_sap | Rañj loses its penultimate nasal before śap, contrasting an unmarked suffix with the same onset.
theorem ranj_sap :
    stems "ranj" .sap = ["raj"] ∧
    stems "ranj" (.other 'a' .neither) = ["ranj"] := by decide

-- coverage: 6.4.27 | ranj_ghan | With ghañ, the action and instrument senses license deletion in rañj while location retains n.
theorem ranj_ghan :
    stems "ranj" .ghan .action = ["raj"] ∧
    stems "ranj" .ghan .instrument = ["raj"] ∧
    stems "ranj" .ghan .location = ["ranj"] := by decide

-- coverage: 6.4.28 | syand_speed | Nasal deletion in syand with ghañ in the speed sense only, before any separate grading rules.
theorem syand_speed :
    stems "syand" .ghan .speed = ["syad"] ∧
    stems "syand" .ghan .ordinary = ["syand"] := by decide

theorem listed_n_lopa :
    stems "und" .ghan (pre := "ava") = ["ud"] ∧
    stems "inD" .ghan = ["iD"] ∧
    stems "und" .man = ["ud"] ∧
    stems "SranT" .ghan (pre := "pra") = ["SraT"] ∧
    stems "SranT" .ghan (pre := "hima") = ["SraT"] ∧
    stems "und" .ghan = ["und"] ∧
    stems "SranT" .ghan = ["SranT"] := by decide

/-- Only for the formations in 6.4.28–29. Join final a with initial u,
or apply the specified initial guṇa for the two unprefixed vowel-initial
forms. No vṛddhi of the a in syad or śrath is performed. -/
def listedJoin (pre base : String) : String :=
  match pre.toList.reverse, base.toList with
  | 'a' :: xs, 'u' :: ys => String.mk (xs.reverse ++ ('o' :: ys))
  | [], 'u' :: ys => String.mk ('o' :: ys)
  | [], 'i' :: ys => String.mk ('e' :: ys)
  | _, _ => pre ++ base

def irregularNoun (pre w : String) (s : Suffix) (sense : Sense := .ordinary) : List String :=
  if listed pre w s ||
      (pre == "" && w == "syand" && s == .ghan && sense == .speed) then
    (stems w s sense pre).map (fun base => listedJoin pre base ++
      (if s == .man then "ma" else "a"))
  else []

-- coverage: 6.4.29 | exceptional_nouns | Derive the five named uninflected stems by n deletion, restricted vowel grading and prefix joining.
theorem exceptional_nouns :
    irregularNoun "" "syand" .ghan .speed = ["syada"] ∧
    irregularNoun "" "syand" .ghan = [] ∧
    irregularNoun "ava" "und" .ghan = ["avoda"] ∧
    irregularNoun "" "inD" .ghan = ["eDa"] ∧
    irregularNoun "" "und" .man = ["odma"] ∧
    irregularNoun "pra" "SranT" .ghan = ["praSraTa"] ∧
    irregularNoun "hima" "SranT" .ghan = ["himaSraTa"] := by decide

-- coverage: 6.4.30 | anc_worship | Worship blocks nasal deletion for añc even with kta, contrasting the non-worship reading.
theorem anc_worship :
    stems "anc" .kta .worship = ["anc"] ∧
    stems "anc" .kta .ordinary = ["ac"] := by decide

-- coverage: 6.4.31 | gerund_blocks | Aniṭ ktvā blocks deletion for skand and syand, contrasting kta. Seṭ ktvā also preserves syand.
theorem gerund_blocks :
    stems "skand" .ktva = ["skand"] ∧ stems "syand" .ktva = ["syand"] ∧
    stems "skand" .kta = ["skad"] ∧ stems "syand" .kta = ["syad"] ∧
    stems "syand" .iKtva = ["syand"] := by decide

-- coverage: 6.4.32 | gerund_optional | Aniṭ ktvā optionally keeps penultimate n in rañj, bhañj and nasal-augmented naś.
theorem gerund_optional :
    stems "ranj" .ktva = ["raj", "ranj"] ∧
    stems "Banj" .ktva = ["Baj", "Banj"] ∧
    stems "nanS" .ktva = ["naS", "nanS"] ∧
    stems "Banj" .kta = ["Baj"] := by decide

theorem j_final_ktva (xs : List Char) :
    stems (String.mk (xs ++ ['n','j'])) .ktva =
      [String.mk (xs ++ ['j']), String.mk (xs ++ ['n','j'])] := by
  change (editN (xs ++ ['n','j']) (gerundChoice (String.mk (xs ++ ['n','j'])))).map
    String.mk = _
  have hj : hal 'j' = true := by decide
  simp [editN, hj, gerundChoice, Choice.outputs]

-- coverage: 6.4.33 | bhanj_cin | Ciṇ permits optional deletion in bhañj without generalizing it to another j-final root.
theorem bhanj_cin :
    stems "Banj" .cin = ["Baj", "Banj"] ∧
    stems "ranj" .cin = ["ranj"] := by decide


/-! ## 6.4.22 and 6.4.34–36

The two śās entries encode the Kāśikā's distinction between teaching and
wishing. Only the verbal base is shown, with no preverb. The output Sis
precedes retroflexion. For 6.4.22 we model two interacting operations
with the same locus and no separate exception. The latter reads the
original base, preserving the result of the earlier substitution.
-/

inductive Verb where
  | teach | wish | kill
  deriving DecidableEq, Repr

def Verb.base : Verb → String
  | .teach | .wish => "SAs"
  | .kill => "han"

def replaceVerb (v : Verb) (s : Suffix) : String :=
  match v, s with
  | .teach, .hi => "SA"
  | .kill, .hi => "ja"
  | .teach, _ =>
    if s == .ang || (s.kngit && s.onset.any hal) then "Sis" else v.base
  | _, _ => v.base

-- coverage: 6.4.34 | teach_vowel | Teaching śās takes short i before aṅ and consonant-initial k or ṅ marked affixes, with lexical and onset controls.
theorem teach_vowel :
    replaceVerb .teach .ang = "Sis" ∧
    replaceVerb .teach .kta = "Sis" ∧
    replaceVerb .teach (.other 'v' .ngit) = "Sis" ∧
    replaceVerb .teach (.other 'a' .ngit) = "SAs" ∧
    replaceVerb .teach (.other 't' .neither) = "SAs" ∧
    replaceVerb .wish (.other 'y' .kit) = "SAs" := by decide

/-- For a single common āśraya, build two parts from the same input.
This does not attempt to find the domain of a rule or resolve competing
edits at a single position. -/
def sharedBase {α : Type} (stem ending : α → String) (w : α) : String :=
  stem w ++ ending w

/-- The relevant portions of 6.4.101 and 6.4.105 for ordinary hi.
Neither hu nor an augmented ending occurs in the two examples. -/
def hiEnding (w : String) : String :=
  match w.toList.reverse with
  | 'a' :: _ => ""
  | c :: _ => if jhal c then "Di" else "hi"
  | _ => "hi"

def imperative (v : Verb) : String :=
  sharedBase (fun root => replaceVerb root .hi) (hiEnding ∘ Verb.base) v

/-- Counterfactual in which the ending sees the replacement. -/
def sequential (v : Verb) : String :=
  let changed := replaceVerb v .hi
  changed ++ hiEnding changed

-- coverage: 6.4.22 | opaque_imperatives | Same-locus invisibility preserves the grounds for dhi after śās and prevents deletion of hi after han.
theorem opaque_imperatives :
    imperative .teach = "SADi" ∧ sequential .teach = "SAhi" ∧
    imperative .kill = "jahi" ∧ sequential .kill = "ja" := by decide

-- coverage: 6.4.35 | whole_shas | Hi replaces teaching śās by śā, overriding the short-i operation otherwise licensed by consonantal onset.
theorem whole_shas :
    Suffix.hi.kngit = true ∧ Suffix.hi.onset.any hal = true ∧
    replaceVerb .teach .hi = "SA" ∧ replaceVerb .teach .kta = "Sis" ∧
    "anu" ++ imperative .teach = "anuSADi" := by decide

-- coverage: 6.4.36 | whole_han | Hi replaces the entire root han by ja, yielding jahi with the original ending.
theorem whole_han :
    replaceVerb .kill .hi = "ja" ∧ imperative .kill = "jahi" ∧
    replaceVerb .kill .sap = "han" := by decide

/-! ## 6.4.37–39

A small lexical sample of roots ending in am or an. The entries yam,
ram, nam, gam and han are among the anudāttopadeśa examples, and we
also take van and the representative tan. The only control outside
this set for lengthening is śam. This model is for the local changes
without san, kvi, hi, or later special provisions. With lyap the
Kāśikā restricts actual optionality to m-final roots. Stems are
shown before tuk or any word-final changes.
-/

def selected (w : String) : Bool :=
  ["yam", "ram", "nam", "gam", "han", "van", "tan"].contains w

/-- Local background lengthening of a before a retained final nasal
in the selected jhal contexts of 6.4.15. -/
def lengthen (w : String) : String :=
  match w.toList.reverse with
  | c :: 'a' :: xs =>
    if c == 'n' || c == 'm' then String.mk (xs.reverse ++ ['A', c]) else w
  | _ => w

def finalNasal (w : String) (s : Suffix) : List String :=
  if selected w then
    if s == .ktic then [w]
    else
      match w.toList.reverse with
      | c :: xs =>
        let short := String.mk xs.reverse
        if s == .lyap then
          if c == 'm' then [short, w] else [short]
        else if s.jhalKngit then [short]
        else [w]
      | _ => [w]
  else if s.jhalKngit then [lengthen w] else [w]

-- coverage: 6.4.37 | final_nasal_lopa | Delete selected final nasals before marked jhal, including van with ktin and tan with a ṅ-marked dental onset.
theorem final_nasal_lopa :
    finalNasal "yam" .ktva = ["ya"] ∧
    finalNasal "gam" .kta = ["ga"] ∧
    finalNasal "van" .ktin = ["va"] ∧
    finalNasal "tan" (.other 't' .ngit) = ["ta"] ∧
    finalNasal "gam" (.other 'y' .kit) = ["gam"] ∧
    finalNasal "yam" (.other 't' .neither) = ["yam"] ∧
    finalNasal "Sam" .kta = ["SAm"] := by decide

-- coverage: 6.4.38 | lyap_final_contrast | Lyap allows both stems with selected m-final roots but only deletion with selected n-final roots.
theorem lyap_final_contrast :
    finalNasal "gam" .lyap = ["ga", "gam"] ∧
    finalNasal "nam" .lyap = ["na", "nam"] ∧
    finalNasal "yam" .lyap = ["ya", "yam"] ∧
    finalNasal "ram" .lyap = ["ra", "ram"] ∧
    finalNasal "han" .lyap = ["ha"] ∧
    finalNasal "van" .lyap = ["va"] ∧
    finalNasal "tan" .lyap = ["ta"] := by decide

-- coverage: 6.4.39 | ktic_preserves | Every selected root retains its nasal and its short vowel before ktic even though the onset is marked jhal.
theorem ktic_preserves (w : String) (h : selected w = true) :
    Suffix.ktic.jhalKngit = true ∧ finalNasal w .ktic = [w] := by
  constructor
  · decide
  · rw [finalNasal, if_pos h]
    rfl

theorem kti_contrast :
    finalNasal "yam" .ktin = ["ya"] ∧
    finalNasal "yam" .ktic = ["yam"] ∧ lengthen "yam" = "yAm" ∧
    finalNasal "van" .ktic = ["van"] ∧
    finalNasal "tan" .ktic = ["tan"] := by decide

end Panini.Batch.B152
