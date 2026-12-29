import Panini.Batch.B008
import Panini.Batch.B032
import Panini.Batch.B065
import Panini.Batch.B131
import Panini.Batch.B197
import Panini.Derivation.Feminine
import Panini.Derivation.FeminineStems

/-!
# Recovering feminine formations from direct forms

Kāśikā on 4.1.35–47, including its supplements on asita, palita and nīla
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
Nyāsa on the inherited accent of harita and on the two accents of jānapadī
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.42.htm

Readings are lexical inputs. They supply a sense, a stem history and, for the
colour rule, the original accent class. The two schools partition the options
for śoṇa as in B065. Following the inclusive account in the Kāśikā we allow
the kn forms also outside the Veda. Register controls stem selection only.
Both registers are tested against the same ordinary direct declension at pause.
We retain the citation accent as separate evidence for two ambiguous ī stems.
No recitation accents, oblique cases or general accent dictionary are inferred.
-/

namespace Panini.Derivation.ColourForms

open Panini.Batch
open B160 (Direct Count)
open B065 (Form Register School tap nip nis bare)
open Panini.Grammar

inductive Reading where
  | coWife | oneHusband | putaWife | agniWife | vrsaWife | manuWife
  | eta | syeta | harita | sveta | prakrta | asita | palita
  | kalmasa | sabala | krsna | sona | harina | gaura | dancer
  | janapada | livelihood | black | otherKala | plant | cloth | blueName
  | patu | bahu | vibhu
  deriving Repr, DecidableEq

/-- Only the normal replacement of a t in these three words supplies a
new dental n. Its left context is one of e, śye, hari. The second field
supplies SLP1 for the single-pada scan. -/
def dental (s : School) (front left : String) : List Form :=
  (B065.colourForms s front 't' true true).map fun f =>
    if f = nip (front ++ "n") ∧ B197.inPada left.toList = 'R'
    then nip (front ++ "ṇ") else f

/-- The supplement blocks simple n. The special kn realization accompanies
the ī branch, with the original t on the ā branch. -/
def kn (s : School) (front : String) : List Form :=
  (B065.colourForms s front 't' true true).map fun f =>
    if f = nip (front ++ "n") then nip (front ++ "kn") else f

/-- In the absence of the livelihood sense, the same añ derivative takes
the general feminine of 4.1.15. -/
def janapadaOther : List Form :=
  if B064.fromSuffix "añ" false = .ngip then [nip "jānapad"] else []

def choose (r : Register) (s : School) : Reading → List Form
  | .coWife => B065.pati (.member .samana) false false
  | .oneHusband => B065.pati (.member .eka) false false
  | .putaWife => B065.wifeForms .putakratu true
  | .agniWife => B065.wifeForms .agni true
  | .vrsaWife => B065.wifeForms .vrsakapi true
  | .manuWife => B065.wifeForms .manu true
  | .eta => dental s "e" "e"
  | .syeta => dental s "śye" "Sye"
  | .harita => dental s "hari" "hari"
  | .sveta => B065.colourForms s "śve" 't' true false
  | .prakrta => B065.colourForms s "prakṛ" 't' false true
  | .asita => kn s "asi"
  | .palita => kn s "pali"
  | .kalmasa => B065.colourForms s "kalmā" 'ṣ' true true
  | .sabala => B065.colourForms s "śaba" 'l' true true
  | .krsna => B065.colourForms s "kṛṣ" 'ṇ' true false
  | .sona => B065.colourForms s "śo" 'ṇ' true true
  | .harina => B065.markedOrGaura "hariṇ" none
  | .gaura => B065.markedOrGaura "gaur" none
  | .dancer => B065.markedOrGaura "nartak" (some 'ṣ')
  | .janapada => janapadaOther
  | .livelihood => B065.lexical42 "jānapad" .livelihood
  | .black => B065.lexical42 "kāl" .colour
  | .otherKala => [tap "kāl"]
  | .plant => B065.lexical42 "nīl" .plantOrAnimal
  | .cloth => [tap "nīl"]
  | .blueName => [nis "nīl", tap "nīl"]
  | .patu => B065.vocalicForms r ⟨"paṭ", .shortU⟩ true false
  | .bahu => B065.vocalicForms r ⟨"bah", .shortU⟩ true false
  | .vibhu => B065.vocalicForms r ⟨"vibh", .shortU⟩ false true

-- coverage: 4.1.39 | t_alternants | Low-final colour words take the optional n with ṅīp, subject to the kn supplement. Neither śveta nor prakṛta qualifies.
-- coverage: 8.4.1 | t_alternants | The r of hari triggers retroflexion of newly supplied n.
-- coverage: 8.4.2 | t_alternants | In the harita derivation the i between r and n is transparent.
-- connects: Panini.Batch.B065 | Panini.Batch.B197 | t_alternants | The n of the optional ṅīp route is dental in enī and śyenī but becomes retroflex in hariṇī.
theorem t_alternants (r : Register) (s : School) :
    choose r s .eta = [nip "en", tap "et"] ∧
    choose r s .syeta = [nip "śyen", tap "śyet"] ∧
    choose r s .harita = [nip "hariṇ", tap "harit"] ∧
    choose r s .sveta = [tap "śvet"] ∧ choose r s .prakrta = [tap "prakṛt"] ∧
    choose r s .asita = [nip "asikn", tap "asit"] ∧
    choose r s .palita = [nip "palikn", tap "palit"] := by
  cases r <;> cases s <;> decide

-- coverage: 4.1.40 | non_t | Low-final kalmāṣa and śabala take ṅīṣ, unlike kṛṣṇa.
-- coverage: 4.1.41 | non_t | The ṣ-marked artisan noun and two members of gaurādi share ṅīṣ.
-- coverage: 4.1.43 | non_t | The eastern teacher admits śoṇī where the other reading has śoṇā.
theorem non_t (r : Register) (s : School) :
    choose r s .kalmasa = [nis "kalmāṣ"] ∧ choose r s .sabala = [nis "śabal"] ∧
    choose r s .krsna = [tap "kṛṣṇ"] ∧ choose r s .dancer = [nis "nartak"] ∧
    choose r s .gaura = [nis "gaur"] ∧ choose r s .harina = [nis "hariṇ"] ∧
    choose r s .sona = [if s = .eastern then nis "śoṇ" else tap "śoṇ"] := by
  cases r <;> cases s <;> decide


/-- The two plural endings both look like as before their effects on the
short u stem. Only jas brings guṇa. Feed the o of that branch into 6.1.78. -/
def shortEnd (d : Direct) (n : Count) : List String :=
  match n with
  | .sg => FeminineStems.inflect "" .bare (if d = .nom then .nom else .acc)
  | _ =>
    (Feminine.localSup? (.keep (.direct d n))).toList.flatMap fun y =>
      (B128.nominal .u .short y .fem .ordinary).flatMap fun
        | ['U'] => ["ū"]
        | ['U','s'] => FeminineStems.pause "ū"
        | ['u','a','s'] =>
          (B176.decline (.short "" .u .fem) .jas).flatMap fun f =>
            if f.last = "o" ∧ f.ending = "as" then
              (VowelJunction.surfaces "" .internal false .o .a "").flatMap FeminineStems.pause
            else []
        | _ => []

def uTail : Direct → Count → String
  | .nom, .sg => "uḥ"
  | .acc, .sg => "um"
  | _, .du => "ū"
  | .nom, .pl => "avaḥ"
  | .acc, .pl => "ūḥ"

-- coverage: 7.3.109 | short_cells | The weak u of the bare option takes guṇa before jas but a long vowel before śas.
-- coverage: 6.1.78 | short_cells | The o of guṇa before the surviving a in jas gives ava before pause visarga.
-- connects: Panini.Batch.B128 | Panini.Batch.B176 | short_cells | The unmerged jas path takes guṇa while the merged feminine śas path yields ūḥ.
-- connects: Panini.Batch.B176 | Panini.Grammar.VowelJunction | short_cells | The o before as supplies av before a.
theorem short_cells (d : Direct) (n : Count) : shortEnd d n = [uTail d n] := by
  cases d <;> cases n <;> decide

/-- Bare forms in this sample all end in u. Avoid treating a missing
derivation as permission to decline an arbitrary bare noun. -/
theorem bare_domain (r : Register) (s : School) (x : Reading) (b : String) :
    bare b ∈ choose r s x ↔
      (x = .manuWife ∧ b = "manu") ∨ (x = .patu ∧ b = "paṭu") ∨
      (x = .bahu ∧ r = .ordinary ∧ b = "bahu") := by
  have h : ∀ r : Register, ∀ s : School, ∀ x : Reading,
      ((choose r s x).filter (fun f => f.suffix == .none)) =
      match x with
      | .manuWife => [bare "manu"]
      | .patu => [bare "paṭu"]
      | .bahu => if r = .ordinary then [bare "bahu"] else []
      | _ => [] := by
    intro a t y
    cases a <;> cases t <;> cases y <;> decide
  have h' := congrArg (fun fs => bare b ∈ fs) (h r s x)
  simp only [List.mem_filter, bare, beq_self_eq_true, and_true] at h'
  unfold bare
  rw [h']
  cases x <;> simp [bare] <;> cases r <;> simp [bare]

/-- The two distinct ī markers use the same segmental template. The
complete B065.Form still accompanies every recovered analysis. -/
def inflect (f : Form) (d : Direct) (n : Count) : List String :=
  match f.suffix with
  | .none => (shortEnd d n).map (String.mk f.base.toList.dropLast ++ ·)
  | .tap => Feminine.inflect f.base .tap d n
  | .nip | .nis => Feminine.inflect f.base .ngip d n

def cell (f : Form) (d : Direct) (n : Count) : String :=
  match f.suffix with
  | .none => String.mk f.base.toList.dropLast ++ uTail d n
  | .tap => f.base ++ Feminine.tail .tap d n
  | .nip | .nis => f.base ++ Feminine.tail .ngip d n

-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | cell_eq | Both ī markers feed the same long-vowel paradigm. The remaining short-u and ā options take their own endings.
theorem cell_eq (f : Form) (d : Direct) (n : Count) : inflect f d n = [cell f d n] := by
  cases f with
  | mk b a h => cases a <;> simp [inflect, cell, short_cells, Feminine.inflect_eq]

def words (r : Register) (s : School) (x : Reading) (d : Direct) (n : Count) :=
  (choose r s x).flatMap fun f => inflect f d n

theorem words_eq (r : Register) (s : School) (x : Reading) (d : Direct) (n : Count) :
    words r s x d n = (choose r s x).map (fun f => cell f d n) := by
  simp only [words, cell_eq]
  induction choose r s x with
  | nil => rfl
  | cons f fs ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

-- coverage: 4.1.35 | wives | The two selected compounds with pati have obligatory patnī and the samāna compound has sa.
-- coverage: 4.1.36 | wives | Pūtakratu in the relation of wife yields the āyī stem.
-- coverage: 4.1.37 | wives | The selected names Agni and Vṛṣākapi mark their substituted vowel high before ṅīp.
-- coverage: 4.1.38 | wives | Manu retains the three options including the bare u stem and distinguishes the specially high ai.
theorem wives (r : Register) (s : School) :
    words r s .coWife .nom .sg = ["sapatnī"] ∧
    words r s .oneHusband .nom .sg = ["ekapatnī"] ∧
    words r s .putaWife .nom .sg = ["pūtakratāyī"] ∧
    choose r s .agniWife = [⟨"agnāy", .nip, true⟩] ∧
    choose r s .vrsaWife = [⟨"vṛṣākapāy", .nip, true⟩] ∧
    (choose r s .manuWife).map Form.newHigh = [true, false, false] ∧
    words r s .manuWife .nom .sg = ["manāyī", "manāvī", "manuḥ"] ∧
    words r s .manuWife .acc .sg = ["manāyīm", "manāvīm", "manum"] := by
  simp only [words_eq]
  cases r <;> cases s <;> decide

-- coverage: 4.1.44 | u_options | Paṭu has a vī option alongside short u.
-- coverage: 4.1.45 | u_options | The ordinary bahu alternatives both survive inflection.
-- coverage: 4.1.46 | u_options | Vedic bahu retains only the ṅīṣ path.
-- coverage: 4.1.47 | u_options | Only the Vedic branch supplies ṅīṣ for vibhu here. The empty ordinary list denotes no local rule.
theorem u_options (s : School) (r : Register) (d : Direct) (n : Count) :
    words r s .patu d n = ["paṭv" ++ Feminine.tail .ngip d n, "paṭ" ++ uTail d n] ∧
    words r s .bahu d n = ["bahv" ++ Feminine.tail .ngip d n] ++
      (if r = .ordinary then ["bah" ++ uTail d n] else []) ∧
    words r s .vibhu d n =
      (if r = .vedic then ["vibhv" ++ Feminine.tail .ngip d n] else []) := by
  simp only [words_eq]
  cases r <;> cases s <;> exact ⟨rfl, rfl, rfl⟩


/-! ## A marker survives as evidence even when two stems sound alike -/

def pMarker : B008.Phone := .c (.stop .labial .voiceless)
def ngMarker : B008.Phone := .c (.stop .velar .nasal)

def instruction : B065.Affix → List B008.Phone
  | .none => []
  | .tap => [.c (.stop .retroflex .voiceless), B008.oral .aa, pMarker]
  | .nip => [ngMarker, B008.oral .ii, pMarker]
  | .nis => [ngMarker, B008.oral .ii, .c .ss]

def audible (a : B065.Affix) := B008.surface (.affix false false) (instruction a)

def pitch (a : B065.Affix) : B032.Pitch :=
  let lost := (B008.analyse (.affix false false) (instruction a)).flatMap B008.Piece.lost
  B032.pitch false (lost.contains pMarker)

-- coverage: 1.3.3 | equal_segments | Final p or ṣ of the feminine suffix is a marker.
-- coverage: 1.3.8 | equal_segments | Initial ṅ is eliminated on both non-taddhita feminine ī suffixes.
-- coverage: 1.3.9 | equal_segments | The two ī instructions have one common overt vowel.
-- coverage: 3.1.3 | equal_segments | The non-pit ṅīṣ gives a high ī.
-- coverage: 3.1.4 | equal_segments | The lost p of ṅīp and ṭāp makes the overt vowel low.
-- connects: Panini.Batch.B008 | Panini.Batch.B032 | equal_segments | Lost consonants determine pit status, independently of the audible vowel.
theorem equal_segments :
    audible .nip = [B008.oral .ii] ∧ audible .nis = [B008.oral .ii] ∧
    audible .tap = [B008.oral .aa] ∧ pitch .nip = .anudatta ∧
    pitch .nis = .udatta ∧ pitch .tap = .anudatta := by decide

inductive Pair where
  | harini | janapadi
  deriving Repr, DecidableEq

def Pair.body : Pair → String
  | .harini => "hariṇ"
  | .janapadi => "jānapad"

def Pair.vowels : Pair → B131.Nuclei
  | .harini => B131.nuclei "hariR"
  | .janapadi => B131.nuclei "jAnapad"

inductive Origin where
  | inherited | suffix
  deriving Repr, DecidableEq

def source : Pair → Origin → Reading
  | .harini, .inherited => .harita
  | .harini, .suffix => .harina
  | .janapadi, .inherited => .janapada
  | .janapadi, .suffix => .livelihood

def formation (p : Pair) : Origin → Form
  | .inherited => nip p.body
  | .suffix => nis p.body

/-- The lexical first peak of harita is input. For jānapada we inspect
the ñ marker of añ on the derivative before appending the feminine ī. -/
def citation (p : Pair) (a : B065.Affix) : Option B131.Trace :=
  if audible a ≠ [B008.oral .ii] then none
  else if pitch a = .udatta then some (B131.lastHigh (p.vowels ++ ['I']))
  else
    let retained := match p with
      | .harini => some (B131.firstHigh p.vowels)
      | .janapadi =>
        (B131.marked .taddhita [.nya] (B131.nuclei "jAnapad") ['a']).map List.dropLast
    retained.map (· ++ [B131.low 'I'])

def trace (p : Pair) (o : Origin) : B131.Trace :=
  let nuclei := p.vowels ++ ['I']
  match o with
  | .inherited => B131.firstHigh nuclei
  | .suffix => B131.lastHigh nuclei

-- coverage: 4.1.15 | pair_origins | Outside the livelihood reading jānapada in añ takes ṅīp.
-- coverage: 4.1.42 | pair_origins | The livelihood reading overrides the general añ rule with ṅīṣ.
-- coverage: 6.1.197 | pair_origins | Inherited initial accent of the ñit derivative jānapada survives the low feminine suffix.
-- connects: Panini.Batch.B064 | Panini.Batch.B065 | pair_origins | The two feminine rules produce distinct markers for one spelling.
-- connects: Panini.Batch.B032 | Panini.Batch.B131 | pair_origins | The low suffix preserves the inherited initial accent, while ṅīṣ gives a final peak.
theorem pair_origins (r : Register) (s : School) (p : Pair) (o : Origin) :
    formation p o ∈ choose r s (source p o) ∧
    citation p (formation p o).suffix = some (trace p o) := by
  cases r <;> cases s <;> cases p <;> cases o <;> decide

theorem separate (p : Pair) (o v : Origin) : trace p o = trace p v ↔ o = v := by
  cases p <;> cases o <;> cases v <;> decide

/-! ## Inverse on an arbitrary candidate lexicon -/

def lexicon : List Reading :=
  [.coWife, .oneHusband, .putaWife, .agniWife, .vrsaWife, .manuWife,
   .eta, .syeta, .harita, .sveta, .prakrta, .asita, .palita,
   .kalmasa, .sabala, .krsna, .sona, .harina, .gaura, .dancer,
   .janapada, .livelihood, .black, .otherKala, .plant, .cloth, .blueName,
   .patu, .bahu, .vibhu]

theorem exhaustive (x : Reading) : x ∈ lexicon := by cases x <;> decide

structure Parse where
  reading : Reading
  form : Form
  row : Direct
  count : Count
  deriving Repr, DecidableEq

def evidence (x : Reading) (f : Form) : Option B131.Trace :=
  match x with
  | .harita | .harina => citation .harini f.suffix
  | .janapada | .livelihood => citation .janapadi f.suffix
  | _ => none

def slots : List (Direct × Count) :=
  [(.nom,.sg), (.acc,.sg), (.nom,.du), (.acc,.du), (.nom,.pl), (.acc,.pl)]

def candidates (r : Register) (s : School) (pool : List Reading) : List Parse :=
  pool.flatMap fun x => (choose r s x).flatMap fun f =>
    slots.map fun (d,n) => ⟨x,f,d,n⟩

/-- Supplying a trace restricts the search to readings with explicit
citation evidence. Omitting it searches the entire supplied pool. -/
def recover (r : Register) (s : School) (pool : List Reading) (word : String)
    (clue : Option B131.Trace := none) : List Parse :=
  (candidates r s pool).filter fun a =>
    decide (word = cell a.form a.row a.count ∧
      (clue = none ∨ evidence a.reading a.form = clue))

theorem recover_iff (r : Register) (s : School) (pool : List Reading) (word : String)
    (clue : Option B131.Trace) (x : Reading) (f : Form) (d : Direct) (n : Count) :
    Parse.mk x f d n ∈ recover r s pool word clue ↔
      x ∈ pool ∧ f ∈ choose r s x ∧ word = cell f d n ∧
      (clue = none ∨ evidence x f = clue) := by
  have hs : (d,n) ∈ slots := by cases d <;> cases n <;> decide
  simp [recover, candidates, List.mem_flatMap, List.mem_map, Prod.exists, hs, and_assoc]
  constructor
  · rintro ⟨⟨a,ha,b,hb,c,j,_,rfl,rfl,rfl,rfl⟩,rest⟩
    exact ⟨ha,hb,rest⟩
  · rintro ⟨hx,hf,rest⟩
    exact ⟨⟨x,hx,f,hf,d,n,hs,rfl,rfl,rfl,rfl⟩,rest⟩


theorem round_trip (r : Register) (s : School) (x : Reading) (d : Direct) (n : Count)
    (word : String) : word ∈ words r s x d n ↔
    ∃ f, Parse.mk x f d n ∈ recover r s lexicon word := by
  simp [words_eq, recover_iff, exhaustive, eq_comm]

def common (p : Pair) (d : Direct) (n : Count) : String :=
  p.body ++ Feminine.tail .ngip d n

theorem routes (r : Register) (s : School) (p : Pair) (o : Origin) :
    choose r s (source p o) = formation p o ::
      (if p = .harini ∧ o = .inherited then [tap "harit"] else []) := by
  cases r <;> cases s <;> cases p <;> cases o <;> decide

theorem word_evidence (p : Pair) (o : Origin) (d : Direct) (n : Count) :
    cell (formation p o) d n = common p d n ∧
    evidence (source p o) (formation p o) = some (trace p o) := by
  constructor
  · cases o <;> rfl
  · cases p <;> cases o <;> decide

/-- No haritā cell can masquerade as either ī paradigm. -/
theorem excludes_t (p : Pair) (d e : Direct) (n m : Count) :
    common p e m ≠ cell (tap "harit") d n := by
  cases p <;> cases d <;> cases e <;> cases n <;> cases m <;> decide

-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | paired_inverse | An unaccented ī cell retains both lexical histories. The direct case is recoverable except in the dual.
theorem paired_inverse (r : Register) (s : School) (p : Pair) (o : Origin) (f : Form)
    (d e : Direct) (n m : Count) (clue : Option B131.Trace) :
    Parse.mk (source p o) f d n ∈ recover r s lexicon (common p e m) clue ↔
      f = formation p o ∧ m = n ∧ (e = d ∨ m = .du) ∧
        (clue = none ∨ some (trace p o) = clue) := by
  rw [recover_iff, routes, List.mem_cons]
  simp only [exhaustive, true_and]
  by_cases h : f = formation p o
  · subst f
    rw [(word_evidence p o d n).1, (word_evidence p o d n).2]
    simp [common, Feminine.cells_eq_iff, and_assoc]
  · simp only [h, false_or, false_and, iff_false]
    rintro ⟨hm, hw, _⟩
    split at hm
    · simp only [List.mem_singleton] at hm
      subst f
      exact excludes_t p d e n m hw
    · contradiction

-- connects: Panini.Batch.B131 | Panini.Derivation.Feminine | accent_inverse | Citation accent separates the otherwise homographic origins in every direct form, including both duals.
theorem accent_inverse (r : Register) (s : School) (p : Pair) (o v : Origin)
    (d e : Direct) (n m : Count) :
    Parse.mk (source p o) (formation p o) d n ∈
      recover r s lexicon (common p e m) (some (trace p v)) ↔
    m = n ∧ (e = d ∨ m = .du) ∧ o = v := by
  simp [paired_inverse, separate]

-- coverage: 4.1.42 | name_overlap | The nīla name has both paradigms. Its plant and garment readings are disjoint across every pair of direct cells.
-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | name_overlap | Combining the semantic ṅīṣ rule and the name supplement gives precisely the two disjoint declensions here.
theorem name_overlap (r : Register) (s : School) (d e : Direct) (n m : Count) :
    words r s .blueName d n = words r s .plant d n ++ words r s .cloth d n ∧
    (∀ w, w ∈ words r s .plant d n → w ∉ words r s .cloth e m) := by
  have hp : choose r s .plant = [nis "nīl"] := by rfl
  simp only [words_eq, hp]
  constructor
  · rfl
  · change ∀ w, w ∈ ["nīl" ++ Feminine.tail .ngip d n] →
       w ∉ ["nīl" ++ Feminine.tail .tap e m]
    simp [Feminine.cells_eq_iff]

-- coverage: 4.1.42 | kala_forms | The colour and other selected kāla readings differ even in the dual.
theorem kala_forms (r : Register) (s : School) (d : Direct) :
    words r s .black d .du = ["kālyau"] ∧ words r s .otherKala d .du = ["kāle"] := by
  simp only [words_eq]
  cases d <;> exact ⟨rfl, rfl⟩

theorem tests :
    words .ordinary .other .harita .acc .pl = ["hariṇīḥ","haritāḥ"] ∧
    words .ordinary .eastern .asita .nom .pl = ["asiknyaḥ","asitāḥ"] ∧
    words .ordinary .other .bahu .nom .pl = ["bahvyaḥ","bahavaḥ"] ∧
    recover .ordinary .other [.harita, .harina] "hariṇīm" =
      [⟨.harita, nip "hariṇ", .acc, .sg⟩, ⟨.harina, nis "hariṇ", .acc, .sg⟩] ∧
    recover .ordinary .other [.janapada, .livelihood] "jānapadyau"
        (some (trace .janapadi .suffix)) =
      [⟨.livelihood, nis "jānapad", .nom, .du⟩, ⟨.livelihood, nis "jānapad", .acc, .du⟩] ∧
    recover .ordinary .other [.asita] "asinī" = [] ∧
    recover .ordinary .other [.harita] "harinī" = [] := by
  simp only [words_eq]
  decide


def schoolSuffix : School → B063.Stri
  | .eastern => .ngip
  | .other => .tap

/-- A surface form of śoṇa in this comparison recovers the school and
number. Both schools allow case ambiguity in the dual. Only the ā
forms allow it also in the plural. -/
-- coverage: 4.1.43 | school_recovery | Every direct cell keeps the distinction between the eastern and other śoṇa formations.
-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | school_recovery | The school determines the shared body’s ā or ī ending and thereby its case ambiguities.
theorem school_recovery (r : Register) (s t : School) (d e : Direct) (n m : Count) :
    (∃ f, Parse.mk .sona f d n ∈
      recover r s lexicon ("śoṇ" ++ Feminine.tail (schoolSuffix t) e m)) ↔
      s = t ∧ n = m ∧ (d = e ∨ n = .du ∨ (s = .other ∧ n = .pl)) := by
  rw [← round_trip, words_eq, (non_t r s).2.2.2.2.2.2]
  change ("śoṇ" ++ Feminine.tail (schoolSuffix t) e m) ∈
      [cell (if s = .eastern then nis "śoṇ" else tap "śoṇ") d n] ↔ _
  rw [List.mem_singleton, eq_comm]
  have h : cell (if s = .eastern then nis "śoṇ" else tap "śoṇ") d n =
      "śoṇ" ++ Feminine.tail (schoolSuffix s) d n := by cases s <;> rfl
  rw [h, Feminine.cells_eq_iff]
  cases s <;> cases t <;> simp [schoolSuffix]

end Panini.Derivation.ColourForms
