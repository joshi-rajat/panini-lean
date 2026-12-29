import Std

/-!
# Compound-final suffixes, Aṣṭādhyāyī 5.4.101–120

Inputs are already parsed compounds with stem spellings in SLP1. Each operation
takes the two members separately where both matter. A decision gives the
right member and the actual marked suffix. An absent decision means that
this fragment licenses nothing. An optional one additionally preserves the
unsuffixed member. We stop before it-deletion, accent, inflection, and sandhi.
In particular, ṣac and ṣa remain distinct. Only 5.4.118–120 explicitly
rewrite a member here. We do not infer a compound type, referent, gender,
or register from spelling.

Readings and examples follow the Kāśikāvṛtti under the corresponding
numbers, with the Bālamanoramā on optional ṭac in 5.4.102, the vārttika
quoted under 5.4.103 and the Nyāsa on lexical nadī in 5.4.110.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.101.htm
  through 5.4.120.htm, especially
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.107.htm
  and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.116.htm
* https://avg-sanskrit.org/recordings/wednesday-class-notes-antoinne-ii/
  (5.4.108–109 and 5.4.112, including both forms of upa + giri).
-/

namespace Panini.Batch.B120

inductive Affix where
  | wac | zac | za | ap | ac
  deriving DecidableEq, Repr

inductive Decision where
  | absent
  | required (right : String) (suffix : Affix)
  | optional (right : String) (suffix : Affix)
  deriving DecidableEq, Repr

def Decision.alternatives : Decision → List (String × Option Affix)
  | .absent => []
  | .required r s => [(r, some s)]
  | .optional r s => [(r, some s), (r, none)]

theorem bare_iff_optional (d : Decision) (r : String) :
    (r, none) ∈ d.alternatives ↔ ∃ s, d = .optional r s := by
  cases d <;> simp [Decision.alternatives, eq_comm]

def twoOrThree (l : String) : Bool := l == "dvi" || l == "tri"

/-! ### Tatpuruṣa

The dvigu branch represents collective numerals and a control with
taddhita-luk. We assume absence of luk in collective khārī examples.
The territorial branch is restricted to the two regions illustrated in the
Kāśikā. Brahman in this branch and with ku/mahat denotes a Brahmin.
The Vedic branch is for other compounds, with gender of the compound.
-/

inductive TatContext where
  | dvigu (taddhitaLuk : Bool)
  | ordinary
  | regional
  | vedic (neuter : Bool)
  deriving DecidableEq, Repr

def anOrAs (r : String) : Bool :=
  match r.toList.reverse with
  | c :: 'a' :: _ => c == 'n' || c == 's'
  | _ => false

def tat (l r : String) : TatContext → Decision
  | .dvigu luk =>
      if !luk && (r == "KArI" || (twoOrThree l && r == "aYjali")) then
        .optional r .wac
      else .absent
  | .ordinary =>
      if (l = "arDa" ∧ r = "KArI") ∨ (l ∈ ["ku", "mahat"] ∧ r = "brahman")
      then .optional r .wac else .absent
  | .regional =>
      if l ∈ ["surAzwra", "avanti"] ∧ r = "brahman"
      then .required r .wac else .absent
  | .vedic neuter =>
      if neuter && anOrAs r then .optional r .wac else .absent

-- coverage: 5.4.101 | khariAlternatives | Optional ṭac in collective dvigu without luk and ordinary ardha + khārī.
theorem khariAlternatives (numeral : String) :
    (tat numeral "KArI" (.dvigu false)).alternatives =
      [("KArI", some .wac), ("KArI", none)] ∧
    tat "arDa" "KArI" .ordinary = .optional "KArI" .wac ∧
    tat "dvi" "KArI" .ordinary = .absent := by
  exact ⟨rfl, by decide⟩

-- coverage: 5.4.102 | anjaliCriterion | ṭac choice for dvi or tri + añjali as dvigu, excluding taddhita-luk.
theorem anjaliCriterion (l : String) (luk : Bool) :
    tat l "aYjali" (.dvigu luk) = .optional "aYjali" .wac ↔
      luk = false ∧ (l = "dvi" ∨ l = "tri") := by
  by_cases h : l = "dvi" <;> simp [tat, twoOrThree, h, show ("aYjali" == "KArI") = false by decide]

example (l : String) : tat l "aYjali" (.dvigu true) = .absent := by rfl
example : tat "dvi" "aYjali" .ordinary = .absent := by decide

-- coverage: 5.4.103 | vedicFinal | Neuter Vedic tatpuruṣa with penultimate a and final n or s, including the optionality gloss.
theorem vedicFinal (l : String) (xs : List Char) (c : Char) (neuter : Bool) :
    let r := String.mk (xs ++ ['a', c])
    tat l r (.vedic neuter) = .optional r .wac ↔
      neuter = true ∧ (c = 'n' ∨ c = 's') := by
  by_cases h : c = 'n' <;> simp [tat, anOrAs, h]

example : tat "deva" "Candas" (.vedic true) = .optional "Candas" .wac ∧
    tat "hasti" "carman" (.vedic true) = .optional "carman" .wac ∧
    tat "bilva" "dAru" (.vedic true) = .absent ∧
    tat "deva" "Candas" .ordinary = .absent := by decide

-- coverage: 5.4.104 | regionalBrahman | Required ṭac for brahman in two territorial designations, excluding deva.
theorem regionalBrahman (l r : String) :
    tat l r .regional = .required r .wac ↔
      (l = "surAzwra" ∨ l = "avanti") ∧ r = "brahman" := by
  simp [tat]

example : tat "deva" "brahman" .ordinary = .absent := by decide

-- coverage: 5.4.105 | brahmanChoice | Ordinary ku or mahat before brahman has a bare alternative alongside ṭac.
theorem brahmanChoice (l : String) :
    ("brahman", none) ∈ (tat l "brahman" .ordinary).alternatives ↔
      l = "ku" ∨ l = "mahat" := by
  simp [tat, show ("brahman" : String) ≠ "KArI" by decide, bare_iff_optional]
  split <;> simp_all

/-! ### Dvandva and avyayībhāva

The phonological tests use underlying final consonants, before devoicing.
For avyayībhāva the four sampled śaradādi members take precedence over
the optional jhay rule. Other entries of that gaṇa and its special
substitutions are outside this fragment. For -an the gender is that of
the original second member, not the indeclinable compound.
-/

def finalIn (r cs : String) : Bool :=
  match r.toList.getLast? with
  | some c => cs.toList.contains c
  | none => false

def dvandva (r : String) (collective : Bool) : Decision :=
  if collective && finalIn r "cCjJYdzh" then .required r .wac else .absent

-- coverage: 5.4.106 | collectiveFinal | Collective dvandva with a final palatal stop or nasal, d, ṣ, or h.
theorem collectiveFinal (xs : List Char) (c : Char) (collective : Bool) :
    let r := String.mk (xs ++ [c])
    dvandva r collective = .required r .wac ↔
      collective = true ∧ c ∈ ['c', 'C', 'j', 'J', 'Y', 'd', 'z', 'h'] := by
  have h : (String.mk (xs ++ [c])).toList.getLast? = some c := List.getLast?_concat
  simp only [dvandva, finalIn, h]
  change (if collective && (['c', 'C', 'j', 'J', 'Y', 'd', 'z', 'h'] : List Char).contains c
    then Decision.required _ .wac else .absent) = _ ↔ _
  split <;> rename_i hp <;> simp only [Bool.and_eq_true, List.contains_iff] at hp
  · exact iff_of_true rfl hp
  · exact iff_of_false (by simp) hp

example : dvandva "tvac" true = .required "tvac" .wac ∧
    dvandva "Sarad" false = .absent ∧ dvandva "Samit" true = .absent := by decide

def sharadGroup : List String := ["Sarad", "vipAS", "anas", "manas"]

def jhay (r : String) : Bool := finalIn r "JBGQDjbgqdKPCWTcwtkp"

def anEnding (r : String) : Bool :=
  match r.toList.reverse with
  | 'n' :: 'a' :: _ => true
  | _ => false

def avyaya (r : String) (neuter : Bool) : Decision :=
  if r ∈ sharadGroup then .required r .wac
  else if anEnding r then
    if neuter then .optional r .wac else .required r .wac
  else if r ∈ ["nadI", "pOrRamAsI", "AgrahAyaRI", "giri"] ∨ jhay r = true
    then .optional r .wac else .absent

-- coverage: 5.4.107 | sharadPriority | Four śaradādi members have obligatory ṭac even where the final stop would allow a choice.
theorem sharadPriority (r : String) (n : Bool) (h : r ∈ sharadGroup) :
    (avyaya r n).alternatives = [(r, some .wac)] := by
  simp [avyaya, h, Decision.alternatives]

example : jhay "Sarad" = true ∧
    avyaya "Sarad" false = .required "Sarad" .wac ∧
    avyaya "dfzad" false = .optional "dfzad" .wac := by decide

-- coverage: 5.4.108 | anRequired | Avyayībhāva with non-neuter -an member requires ṭac.
theorem anRequired (r : String) (h : anEnding r = true) :
    avyaya r false = .required r .wac := by
  by_cases hs : r ∈ sharadGroup <;> simp [avyaya, h, hs]

-- coverage: 5.4.109 | neuterAnChoice | Neuter -an members outside the sampled gaṇa admit the bare branch too.
theorem neuterAnChoice (r : String) (h : anEnding r = true)
    (hs : r ∉ sharadGroup) :
    (avyaya r true).alternatives = [(r, some .wac), (r, none)] ∧
    (r, none) ∉ (avyaya r false).alternatives := by
  simp [avyaya, h, hs, Decision.alternatives]

example : avyaya "rAjan" false = .required "rAjan" .wac ∧
    avyaya "carman" true = .optional "carman" .wac := by decide

-- coverage: 5.4.110 | longIVariants | Optional ṭac for lexical nadī, paurṇamāsī and āgrahāyaṇī, excluding a generic long ī.
theorem longIVariants (r : String) (h : r ∈ ["nadI", "pOrRamAsI", "AgrahAyaRI"]) :
    (avyaya r false).alternatives = [(r, some .wac), (r, none)] ∧
    avyaya "kumArI" false = .absent := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 5.4.111 | jhayChoice | Final oral stop gives optional ṭac outside the restricted śaradādi group.
theorem jhayChoice (r : String) (n : Bool) (hs : r ∉ sharadGroup)
    (ha : anEnding r = false) (hj : jhay r = true) :
    (avyaya r n).alternatives = [(r, some .wac), (r, none)] := by
  simp [avyaya, hs, ha, hj, Decision.alternatives]

example : avyaya "samiD" false = .optional "samiD" .wac ∧
    avyaya "vAc" false = .optional "vAc" .wac ∧
    avyaya "vAr" false = .absent := by decide

-- coverage: 5.4.112 | giriChoice | Senaka's giri option with both outcomes in avyayībhāva alone in this comparison.
theorem giriChoice :
    (avyaya "giri" false).alternatives = [("giri", some .wac), ("giri", none)] ∧
    tat "upa" "giri" .ordinary = .absent ∧ jhay "giri" = false := by decide

/-! ### Bahuvrīhi

The semantic annotations distinguish referring to a body part from a
literal or metaphorical resemblance, wood with finger-like projections
from a hand, and a principal ordinal from an incidental one. We use two
feminine ordinals. We take pramāṇī lexically. The model stops before the
later options for e.g. su + sakthi in 5.4.121, so those environments are
outside the domain. For nāsikā we sample pra and ud as preverbs and
exclude the special vi reading and supplementary rules on khura/khara.
The input spelling bahis precedes voicing and the substitutions on final s.
-/

inductive Sense where
  | anatomy
  | wood
  | ordinal (principal : Bool)
  | name
  | other
  deriving DecidableEq, Repr

def truncate (r : String) (n : Nat) : String :=
  String.mk (r.toList.reverse.drop n).reverse

/-- Only the eight lexically stipulated pairs with their conventional
meanings. The first five lose a final portion, the last three share
the right-hand allomorph pad. -/
def special (l r : String) : Decision :=
  if l = "su" ∧ r ∈ ["prAtar", "Svas"] then .required (truncate r 2) .ac
  else if (l, r) ∈ [("su", "divA"), ("SAri", "kukzi"), ("catur", "aSri")]
    then .required (truncate r 1) .ac
  else if l ∈ ["eRI", "aja", "prozWa"] ∧ r = "pAda" then .required "pad" .ac
  else .absent

def bahu (l r : String) (s : Sense) : Decision :=
  if r ∈ ["sakTi", "akzi"] then
    if s = .anatomy then .required r .zac else .absent
  else if r = "aNguli" then
    if s = .wood then .required r .zac else .absent
  else if r = "mUrDan" then
    if twoOrThree l then .required r .za else .absent
  else if r ∈ ["paYcamI", "daSamI"] then
    if s = .ordinal true then .required r .ap else .absent
  else if r = "pramARI" then .required r .ap
  else if r = "loman" then
    if l ∈ ["antar", "bahis"] then .required r .ap else .absent
  else if r = "nAsikA" then
    if (s = .name ∧ l ≠ "sTUla") ∨ l ∈ ["pra", "ud"]
    then .required "nas" .ac else .absent
  else special l r

-- coverage: 5.4.113 | anatomicalOnly | Bahuvrīhi in sakthi or akṣi with anatomical meaning gets ṣac, excluding later special environments.
theorem anatomicalOnly (l r : String) (s : Sense) (h : r ∈ ["sakTi", "akzi"]) :
    bahu l r s = .required r .zac ↔ s = .anatomy := by
  simp [bahu, h]

example : bahu "dIrGa" "sakTi" .anatomy = .required "sakTi" .zac ∧
    bahu "dIrGa" "sakTi" .other = .absent ∧
    bahu "dIrGa" "jAnu" .anatomy = .absent := by decide

-- coverage: 5.4.114 | woodOnly | Bahuvrīhi in aṅguli referring to wood with finger-like parts gets ṣac.
theorem woodOnly (l : String) (s : Sense) :
    bahu l "aNguli" s = .required "aNguli" .zac ↔ s = .wood := by
  cases s <;> first | rfl | simp [bahu]

example : bahu "paYca" "aNguli" .wood = .required "aNguli" .zac ∧
    bahu "paYca" "aNguli" .anatomy = .absent := by decide

-- coverage: 5.4.115 | headNumeral | Exact numeral pair for ṣa on mūrdhan in a bahuvrīhi.
theorem headNumeral (l : String) (s : Sense) :
    bahu l "mUrDan" s = .required "mUrDan" .za ↔ l = "dvi" ∨ l = "tri" := by
  change (if twoOrThree l then Decision.required "mUrDan" .za else .absent) = _ ↔ _
  by_cases h : l = "dvi" <;> simp [twoOrThree, h]

example : bahu "uccEs" "mUrDan" .anatomy = .absent := by decide

-- coverage: 5.4.116 | principalOrdinal | Bahuvrīhi ap for two principal feminine ordinals and separately the lexical pramāṇī.
theorem principalOrdinal (l r : String) (h : r ∈ ["paYcamI", "daSamI"]) :
    bahu l r (.ordinal true) = .required r .ap ∧
    bahu l r (.ordinal false) = .absent ∧
    bahu l "pramARI" .other = .required "pramARI" .ap := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.117 | hairPosition | Bahuvrīhi in loman takes ap with antar and bahis.
theorem hairPosition (l : String) (s : Sense) :
    bahu l "loman" s = .required "loman" .ap ↔
      l = "antar" ∨ l = "bahis" := by
  change (if l ∈ ["antar", "bahis"] then Decision.required "loman" .ap else .absent) = _ ↔ _
  by_cases h : l = "antar" <;> simp [h]

example : bahu "su" "loman" .other = .absent := by decide

-- coverage: 5.4.118 | noseName | Named bahuvrīhi in nāsikā substitutes nas with ac, excluding sthūla.
theorem noseName (l : String) :
    bahu l "nAsikA" .name = .required "nas" .ac ↔ l ≠ "sTUla" := by
  change (if (Sense.name = .name ∧ l ≠ "sTUla") ∨ l ∈ ["pra", "ud"]
      then Decision.required "nas" .ac else .absent) = _ ↔ _
  by_cases h : l = "sTUla"
  · subst l
    decide
  · simp [h]

-- coverage: 5.4.119 | nosePreverb | Non-name bahuvrīhi with pra or ud also substitutes nas with ac.
theorem nosePreverb (l : String) :
    bahu l "nAsikA" .other = .required "nas" .ac ↔ l = "pra" ∨ l = "ud" := by
  change (if (Sense.other = .name ∧ l ≠ "sTUla") ∨ l ∈ ["pra", "ud"]
      then Decision.required "nas" .ac else .absent) = _ ↔ _
  by_cases h : l = "pra" <;> simp [h]

example : bahu "go" "nAsikA" .name = .required "nas" .ac ∧
    bahu "go" "nAsikA" .other = .absent ∧
    bahu "sTUla" "nAsikA" .name = .absent ∧
    bahu "ud" "nAsikA" .other = .required "nas" .ac := by decide

/-- Join only the special ac forms in 5.4.120, where ac contributes a
and no other join operation is needed. -/
def specialStem (l r : String) : Option String :=
  match bahu l r .other with
  | .required base .ac => if r = "nAsikA" then none else some (l ++ base ++ "a")
  | _ => none

-- coverage: 5.4.120 | stipulatedStems | Derive all eight listed ac stems by truncation or pad substitution, rejecting swapped pairs.
theorem stipulatedStems :
    [("su", "prAtar"), ("su", "Svas"), ("su", "divA"), ("SAri", "kukzi"),
     ("catur", "aSri"), ("eRI", "pAda"), ("aja", "pAda"), ("prozWa", "pAda"),
     ("su", "kukzi"), ("SAri", "prAtar")].map (fun lr => specialStem lr.1 lr.2) =
    [some "suprAta", some "suSva", some "sudiva", some "SArikukza", some "caturaSra",
     some "eRIpada", some "ajapada", some "prozWapada", none, none] := by decide

end Panini.Batch.B120
