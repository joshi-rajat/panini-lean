import Std

/-!
# First members before an uttarapada, 6.3.19–38

Local decisions on analysed two-member formations. Outputs are IAST stems
or supplied case forms before external sandhi. In particular a retained
genitive and its bare stem remain distinct even when the next sound changes.
No inference of compound eligibility, relation, accent or ritual association.

* Numbering follows the pinned ashtadhyayi-com/data sūtras (1ad4bfdf).
* Kāśikāvṛtti 6.3.13, 18–38, 42, including controls and variant readings
  https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/तृतीयः_पादः
* Nyāsa on 6.3.25 for the exceptional putra context and final n deletion
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.25.htm
* Nyāsa and Bālamanoramā on 6.3.28 for the scope of vṛddhi and Viṣṇu
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.28.htm
* Nyāsa on 6.3.35–36 for paṭvī, enī and the separate mānin environment
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.35.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.36.htm
* Nyāsa and Bālamanoramā on 6.3.37 for the derivational restriction on k
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.37.htm

Coverage is restricted to the readings specified below. The source editions
sometimes differ in numbering, so the text and the commentary headings
determine the correspondence.
-/

namespace Panini.Batch.B145

inductive Register where
  | speech | vedic
  deriving DecidableEq

/-! ## Case retention

The input to the locative prohibitions has already been analysed for
earlier permissions. We restrict the in-class to ordinary derivatives such
as vartin, excluding the special vāsin of 6.3.18. For bandh the history
of bandha distinguishes two homonyms. In the ghañ case the earlier
option of 6.3.13 is supplied in the list.
-/

inductive LocativeHead where
  | inDerivative (base : String)
  | siddha | baddha | bandhaAc | bandhaGhan | stha
  deriving DecidableEq

def LocativeHead.stem : LocativeHead → String
  | .inDerivative b => b ++ "in"
  | .siddha => "siddha"
  | .baddha => "baddha"
  | .bandhaAc | .bandhaGhan => "bandha"
  | .stha => "stha"

/-- Reinstating luk gives the bare left stem. The list otherwise passes
through unchanged. -/
def locative (r : Register) (head : LocativeHead) (bare : String)
    (prior : List String) : List String :=
  match head with
  | .bandhaGhan => prior
  | .stha => if r = .speech then [bare] else prior
  | _ => [bare]

-- coverage: 6.3.19 | locative_prohibition | Ordinary in derivatives, siddha and sampled bandh forms suppress locative retention in both registers.
theorem locative_prohibition (r : Register) (h : LocativeHead)
    (hn : h ≠ .bandhaGhan) (hs : h ≠ .stha) (b : String) (prior : List String) :
    locative r h b prior = [b] := by
  cases h <;> simp_all [locative]

theorem bandha_history (r : Register) :
    LocativeHead.bandhaAc.stem = LocativeHead.bandhaGhan.stem ∧
    locative r .bandhaAc "cakra" ["cakre", "cakra"] = ["cakra"] ∧
    locative r .bandhaGhan "cakra" ["cakre", "cakra"] = ["cakre", "cakra"] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 6.3.20 | stha_retention | A distinct previously licensed locative survives before stha exactly in the Vedic register.
theorem stha_retention (r : Register) (b l : String) (different : l ≠ b)
    (prior : List String) :
    l ∈ locative r .stha b prior ↔ r = .vedic ∧ l ∈ prior := by
  cases r <;> simp [locative, different]

inductive Role where
  | learning | kin | other
  deriving DecidableEq

structure Nominal where
  stem : String
  role : Role

def finalR (s : String) : Bool := s.toList.getLast? == some 'ṛ'

/-- Kāśikā on 6.3.23 requires related vocabulary on both sides. The
roles can differ, as in hotṛ with putra and pitṛ with antevāsin. -/
def related (x y : Nominal) : Bool :=
  finalR x.stem && x.role != .other && y.role != .other

def specialKin (s : String) : Bool := s == "svasṛ" || s == "pati"

/-- In the abuse sample the left words do not independently qualify
for 6.3.23. We omit the supplementary lexical cases under 6.3.21.
The optional lists put the retained case first. -/
def genitive (x y : Nominal) (gen : String) (abuse : Bool) : List String :=
  if abuse then
    if y.stem = "putra" then [gen, x.stem] else [gen]
  else if related x y then
    if specialKin y.stem then [gen, x.stem] else [gen]
  else [x.stem]

-- coverage: 6.3.21 | abuse_aluk | A genitive in the invective sample is retained obligatorily away from putra.
theorem abuse_aluk (x y : Nominal) (gen : String) (h : y.stem ≠ "putra") :
    genitive x y gen true = [gen] := by
  simp [genitive, h]

-- coverage: 6.3.22 | putra_option | For a nonrelational first member before putra, both alternatives occur only in abuse.
theorem putra_option (x : Nominal) (gen : String) (abuse : Bool)
    (hx : x.role = .other) :
    genitive x ⟨"putra", .kin⟩ gen abuse =
      if abuse then [gen, x.stem] else [x.stem] := by
  cases abuse <;> simp [genitive, related, hx]

-- coverage: 6.3.23 | related_iff | Neutral genitive retention requires final ṛ and relation vocabulary on each side.
theorem related_iff (x y : Nominal) (gen : String) (hne : gen ≠ x.stem) :
    gen ∈ genitive x y gen false ↔
    finalR x.stem = true ∧ x.role ≠ .other ∧ y.role ≠ .other := by
  simp only [genitive, Bool.false_eq_true, if_false]
  by_cases h : related x y = true
  · have p := h
    simp [related, and_assoc] at p
    simp [h, p, p.1, p.2.1, p.2.2]
    split <;> simp
  · simp [h, hne]
    simpa [related, and_assoc] using h

-- coverage: 6.3.24 | kin_option | Both retention and deletion are admitted before svasṛ or pati in the qualified neutral domain.
theorem kin_option (x y : Nominal) (gen : String) (h : related x y = true) :
    genitive x y gen false = [gen, x.stem] ↔
      y.stem = "svasṛ" ∨ y.stem = "pati" := by
  by_cases hy : y.stem = "svasṛ" <;> simp [genitive, h, specialKin, hy]

def father : Nominal := ⟨"pitṛ", .kin⟩
def mother : Nominal := ⟨"mātṛ", .kin⟩
def son : Nominal := ⟨"putra", .kin⟩
def priest : Nominal := ⟨"hotṛ", .learning⟩

theorem case_controls :
    genitive ⟨"caura", .other⟩ ⟨"kula", .other⟩ "caurasya" true = ["caurasya"] ∧
    genitive ⟨"dāsī", .other⟩ son "dāsyāḥ" true = ["dāsyāḥ", "dāsī"] ∧
    genitive priest son "hotuḥ" false = ["hotuḥ"] ∧
    genitive father ⟨"antevāsin", .learning⟩ "pituḥ" false = ["pituḥ"] ∧
    genitive father ⟨"dhana", .other⟩ "pituḥ" false = ["pitṛ"] ∧
    genitive ⟨"ācārya", .learning⟩ son "ācāryasya" false = ["ācārya"] ∧
    genitive father ⟨"svasṛ", .kin⟩ "pituḥ" false = ["pituḥ", "pitṛ"] ∧
    genitive ⟨"duhitṛ", .kin⟩ ⟨"pati", .kin⟩ "duhituḥ" false =
      ["duhituḥ", "duhitṛ"] := by decide

/-! ## Dvandvas

The following use the audible result of ānaṅ after deletion of n. We
model single-codepoint finals in normalized IAST. No general phoneme
segmentation, external sandhi, or licensing of a new pair is intended.
-/

def replaceFinal (s ending : String) := String.mk s.toList.dropLast ++ ending

def relationDvandva (x y : Nominal) : String :=
  if related x y && (finalR y.stem || y.stem == "putra") then
    replaceFinal x.stem "ā"
  else x.stem

-- coverage: 6.3.25 | relation_dvandva | For two related words with ṛ-final first, replace its final by ā before another ṛ stem or putra.
theorem relation_dvandva (x y : Nominal) (h : related x y = true) :
    relationDvandva x y =
      if finalR y.stem = true ∨ y.stem = "putra"
      then String.mk x.stem.toList.dropLast ++ "ā" else x.stem := by
  simp [relationDvandva, h, replaceFinal]

/-- Genitive and coordinate constructions share the left-side test but
give different results before the same words. -/
theorem genitive_vs_coordinate :
    genitive father son "pituḥ" false = ["pituḥ"] ∧
    relationDvandva father son = "pitā" ∧
    relationDvandva father ⟨"pitāmaha", .kin⟩ = "pitṛ" ∧
    relationDvandva priest ⟨"potṛ", .learning⟩ = "hotā" ∧
    relationDvandva ⟨"tāta", .kin⟩ son = "tāta" := by decide

inductive Association where
  | familiar | jointOffering | unestablished
  deriving DecidableEq

inductive FirstDeity where
  | indra | agni | div | usas | vayu | siva
  deriving DecidableEq

inductive LastDeity where
  | varuna | soma | brhaspati | vayu | visnu | indra | marut
  | prthivi | bhumi | nakta | vaisravana
  deriving DecidableEq

/-- In the derivative examples the first stem can have undergone vṛddhi
while the second has not. The derivational history is supplied only
for Agni. Right-member identity is lexical, independent of its grade. -/
inductive Grade where
  | plain | firstOnly | both
  deriving DecidableEq

def FirstDeity.stem (grade : Grade) : FirstDeity → String
  | .indra => "indra"
  | .agni => if grade = .plain then "agni" else "āgni"
  | .div => "div"
  | .usas => "uṣas"
  | .vayu => "vāyu"
  | .siva => "śiva"

/-- Kāśikā includes joint offerings and familiar pairs, and excludes
Vāyu on either side. For Agni the short i of 6.3.28 takes precedence
over both ī and ā, subject to the Viṣṇu proviso. -/
def deity (a : Association) (x : FirstDeity) (y : LastDeity)
    (g : Grade := .plain) : List String :=
  let s := x.stem g
  if a = .unestablished ∨ x = .vayu ∨ y = .vayu then [s]
  else match x with
    | .div => if y = .prthivi then ["dyāvā", "divas"] else ["dyāvā"]
    | .usas => ["uṣāsā"]
    | .agni =>
      if g = .both ∧ y ≠ .visnu then [replaceFinal s "i"]
      else if y = .soma ∨ y = .varuna then [replaceFinal s "ī"]
      else [replaceFinal s "ā"]
    | _ => [replaceFinal s "ā"]

-- coverage: 6.3.26 | indra_aa | Accepted associations with Indra first apply ānaṅ, excluding the Vāyu proviso.
theorem indra_aa (a : Association) (y : LastDeity) :
    deity a .indra y = ["indrā"] ↔ a ≠ .unestablished ∧ y ≠ .vayu := by
  cases a <;> cases y <;> decide

theorem no_association (x : FirstDeity) (y : LastDeity) :
    deity .unestablished x y = [x.stem .plain] := by
  simp [deity]

-- coverage: 6.3.27 | agni_long | In the unstrengthened associated sample only Soma and Varuṇa yield agnī.
theorem agni_long (y : LastDeity) :
    deity .jointOffering .agni y = ["agnī"] ↔ y = .soma ∨ y = .varuna := by
  cases y <;> decide

-- coverage: 6.3.28 | agni_short | In established Agni pairs with both members strengthened, short i overrides ā and ī outside the two exclusions.
theorem agni_short (y : LastDeity) (h : y ≠ .vayu) :
    deity .jointOffering .agni y .both = ["āgni"] ↔ y ≠ .visnu := by
  cases y <;> first | contradiction | decide

theorem agni_controls :
    deity .jointOffering .agni .varuna = ["agnī"] ∧
    deity .jointOffering .agni .varuna .both = ["āgni"] ∧
    deity .jointOffering .agni .marut .both = ["āgni"] ∧
    deity .jointOffering .agni .indra .firstOnly = ["āgnā"] ∧
    deity .jointOffering .agni .visnu .both = ["āgnā"] ∧
    deity .jointOffering .agni .vayu = ["agni"] ∧
    deity .unestablished .siva .vaisravana = ["śiva"] := by decide

-- coverage: 6.3.29 | div_dyava | Every eligible div pair in the sample licenses the whole-stem substitute dyāvā.
-- coverage: 6.3.30 | div_dyava | Only Pṛthivī adds divas alongside dyāvā.
theorem div_dyava (y : LastDeity) (h : y ≠ .vayu) :
    "dyāvā" ∈ deity .familiar .div y ∧
    ("divas" ∈ deity .familiar .div y ↔ y = .prthivi) := by
  cases y <;> first | contradiction | decide

-- coverage: 6.3.31 | dawn | The associated uṣas sample gives uṣāsā instead of a final-only replacement.
theorem dawn (a : Association) (h : a ≠ .unestablished) :
    deity a .usas .nakta = ["uṣāsā"] ∧
    deity a .usas .nakta ≠ [replaceFinal "uṣas" "ā"] := by
  cases a <;> first | contradiction | decide

/-- A local pair of dual forms. A school choice selects the first
analysis. The Vedic reverse-order reading is added only in its register.
For these two right members we supply the dual allomorphs ar-au and
ar-ā directly, without deriving 7.1.39 or 7.3.110. -/
def parents (northern : Bool) (r : Register) : List String :=
  let first := if northern then replaceFinal mother.stem "ara"
               else relationDvandva mother father
  let regular := first ++ replaceFinal father.stem "arau"
  let reversed := replaceFinal father.stem "arā" ++ replaceFinal mother.stem "arā"
  if r = .vedic then [regular, reversed] else [regular]

-- coverage: 6.3.32 | mother_first | For the spoken parent dual the northern reading gives mātara instead of ordinary mātā.
theorem mother_first (northern : Bool) :
    parents northern .speech =
      if northern then ["mātarapitarau"] else ["mātāpitarau"] := by
  cases northern <;> decide

-- coverage: 6.3.33 | father_first | The special reversed parent dual is admitted only for the Vedic register in this sample.
theorem father_first (northern : Bool) (r : Register) :
    "pitarāmātarā" ∈ parents northern r ↔ r = .vedic := by
  cases northern <;> cases r <;> decide

/-! ## Puṃvadbhāva

We select a pre-sandhi base. All first members here are feminine.
The lexicon gives the corresponding masculine stem in the *same*
sense when one exists. The grammatical analysis supplies ūṅ, the
origin of a potential penultimate k, and name or ordinal status.
The model excludes 6.3.39–43 interactions, notably karmadhāraya and
the later reinstatements and shortening rules. The suffix sample is
drawn from the Kāśikā's explicit enumeration with kṛtvasuc as boundary.
-/

inductive Origin where
  | vu | taddhita | other
  deriving DecidableEq

inductive Use where
  | common | name | ordinal
  deriving DecidableEq

structure Feminine where
  form : String
  masculine : Option String
  ung : Bool := false
  origin : Origin := .other
  use : Use := .common

def plain (f m : String) : Feminine := { form := f, masculine := some m }

def priyadi : List String :=
  ["priyā", "manojñā", "kalyāṇī", "subhagā", "durbhagā", "bhakti", "sacivā",
   "ambā", "kāntā", "kṣāntā", "samā", "capalā", "duhitṛ", "vāmā"]

inductive Suffix where
  | tasil | tral | carat | pasap | krtvasuc
  deriving DecidableEq

/-- The two indices in a compound represent referents. Their equality,
the gender and principal ordinal status of the head are checked only
for the ordinary compound rule. mānin is identified by its lexical stem. -/
inductive Environment where
  | head (stem : String) (leftId rightId : Nat) (feminine mainOrdinal : Bool)
  | suffix (s : Suffix)
  | kyang

def Environment.triggers : Environment → Bool
  | .head s i j fem ord =>
    s == "mānin" || (i == j && fem && !ord && !priyadi.contains s)
  | .suffix s => s != .krtvasuc
  | .kyang => true

def blockedK (x : Feminine) : Bool :=
  x.origin != .other && x.form.toList.dropLast.getLast? == some 'k'

def pumvad (x : Feminine) (e : Environment) : String :=
  if x.ung || blockedK x || x.use != .common then x.form
  else if e.triggers then x.masculine.getD x.form else x.form

-- coverage: 6.3.34 | compound_condition | Ordinary unblocked feminine pair in a bahuvrīhi with coreference, head gender, principal ordinal and priyādi tests.
theorem compound_condition (f m s : String) (hs : s ≠ "mānin")
    (i j : Nat) (fem ord : Bool) :
    pumvad (plain f m) (.head s i j fem ord) =
      if i = j ∧ fem = true ∧ ord = false ∧ s ∉ priyadi then m else f := by
  simp [pumvad, plain, blockedK, Environment.triggers, hs, and_assoc]

theorem no_counterpart_or_ung (x : Feminine) (e : Environment)
    (h : x.masculine = none ∨ x.ung = true) : pumvad x e = x.form := by
  rcases h with h | h <;> simp [pumvad, h]

-- coverage: 6.3.35 | suffix_condition | In the unblocked sample tasil, tral, caraṭ and pāśap take the masculine base, excluding kṛtvasuc.
theorem suffix_condition (f m : String) (s : Suffix) :
    pumvad (plain f m) (.suffix s) = if s = .krtvasuc then f else m := by
  cases s <;> simp [pumvad, plain, blockedK, Environment.triggers]

-- coverage: 6.3.36 | kyang_manin | Kyaṅ and mānin select the unblocked masculine counterpart independently of coreference and gender.
theorem kyang_manin (f m : String) (i j : Nat) (fem : Bool) :
    pumvad (plain f m) .kyang = m ∧
    pumvad (plain f m) (.head "mānin" i j fem false) = m := by
  simp [pumvad, plain, blockedK, Environment.triggers]

-- coverage: 6.3.37 | derived_k | A penultimate k from vu or taddhita blocks substitution across the represented environments.
theorem derived_k (x : Feminine) (e : Environment)
    (hk : x.form.toList.dropLast.getLast? = some 'k')
    (ho : x.origin = .vu ∨ x.origin = .taddhita) : pumvad x e = x.form := by
  have hblocked : blockedK x = true := by
    unfold blockedK
    rw [hk]
    rcases ho with h | h <;> simp [h]
  simp [pumvad, hblocked]

-- coverage: 6.3.38 | name_ordinal | A name or ordinal in first position retains its feminine stem across the represented environments.
theorem name_ordinal (x : Feminine) (e : Environment)
    (h : x.use = .name ∨ x.use = .ordinal) : pumvad x e = x.form := by
  rcases h with h | h <;> simp [pumvad, h]

def wifeHead : Environment := .head "bhāryā" 0 0 true false

theorem compound_controls :
    pumvad (plain "darśanīyā" "darśanīya") wifeHead = "darśanīya" ∧
    pumvad { form := "khaṭvā", masculine := none } wifeHead = "khaṭvā" ∧
    pumvad { plain "brahmabandhū" "brahmabandhu" with ung := true }
      wifeHead = "brahmabandhū" ∧
    pumvad (plain "kalyāṇī" "kalyāṇa") (.head "mātṛ" 0 1 true false) = "kalyāṇī" ∧
    pumvad (plain "kalyāṇī" "kalyāṇa") (.head "pradhāna" 0 0 false false) = "kalyāṇī" ∧
    pumvad (plain "kalyāṇī" "kalyāṇa") (.head "pañcamī" 0 0 true true) = "kalyāṇī" ∧
    pumvad (plain "kalyāṇī" "kalyāṇa") (.head "priyā" 0 0 true false) = "kalyāṇī" :=
  by decide

theorem derivation_controls :
    pumvad (plain "paṭvī" "paṭu") (.suffix .pasap) = "paṭu" ∧
    pumvad (plain "enī" "eta") .kyang = "eta" ∧
    pumvad (plain "darśanīyā" "darśanīya") (.head "mānin" 1 2 false false) =
      "darśanīya" ∧
    pumvad { plain "pācikā" "pācaka" with origin := .vu } wifeHead = "pācikā" ∧
    pumvad { plain "madrikā" "madraka" with origin := .taddhita } .kyang = "madrikā" ∧
    pumvad (plain "pākā" "pāka") wifeHead = "pāka" ∧
    pumvad { plain "dattā" "datta" with use := .name } .kyang = "dattā" ∧
    pumvad { plain "pañcamī" "pañcama" with use := .ordinal } (.suffix .pasap) =
      "pañcamī" := by decide

end Panini.Batch.B145
