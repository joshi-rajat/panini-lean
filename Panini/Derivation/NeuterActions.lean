import Panini.Derivation.ActionNoun
import Panini.Derivation.Feminine
import Panini.Derivation.RestrictedCompounds
import Panini.Batch.B170
import Panini.Batch.B176
import Panini.Batch.B197
import Panini.Grammar.Phonemes

/-!
# What the derivative denotes, Aṣṭādhyāyī 3.3.108–117

Each request below fixes a lexical reading, including any accompanying
nominal. The expressed gender and role of the derivative are separate
arguments. Thus an object can accompany an action noun (116), whereas
a vessel can itself be the locus denoted (117). The exceptional object
reading in 113 requires a specified lexical referent. The inverse can
leave the role unresolved, even on a fully specified inflected word.

The samples follow the Kāśikā lists, including the three earlier
feminine alternatives for kṛ, and B054's intransitive reading for
action kta. Only the selected alternatives are queried. Where a sample
asks for one suffix family, an empty list only rules out that family.
We work before accent and external sandhi, with ordinary direct
(nominative and accusative) inflection at pause. A role and a number
are morphological inputs, with no claim that every plural of an
abstract noun is idiomatic in the cited use.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.117.htm
* Monier-Williams, karaṇa, neuter senses of making and instrument
  https://www.wisdomlib.org/definition/karana
-/

namespace Panini.Derivation.NeuterActions

open Batch Grammar
open B054 (Affix Gender Role)
open B160 (Direct Count)

/-! ## Direct inflection

Keep the short i of iñ, ani and ktin apart from the long feminine
vowels. B176 supplies guṇa before jas but leaves the vowel short before
śas. Identify the surviving ending before invoking the vowel rules.
* https://www.learnsanskrit.org/guide/nominals/i-and-u-stems/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
-/

def slot : Direct → Count → B176.Slot
  | .nom,.sg => .nom | .nom,.du => .nomDual | .nom,.pl => .jas
  | .acc,.sg => .acc | .acc,.du => .accDual | .acc,.pl => .accPlural

def iJoin (x : B176.Form) : List String :=
  match x.last, x.aug, x.ending with
  | "e", "", "as" =>
    (VowelJunction.primary .internal .e .a).flatMap fun r =>
      Paradigm.pause (r.surface "" "s")
  | "i", "", e =>
    let localEnd : Option B128.Sup :=
      match e with
      | "s" => some .su | "au" => some .au
      | "am" => some .am | "as" => some .shas
      | _ => none
    localEnd.toList.flatMap fun ending =>
      (B128.nominal .i .short ending .fem .ordinary).flatMap fun ys =>
        (Phonemes.slpToIAST? (String.mk ys)).toList.flatMap Paradigm.pause
  | _, _, _ => []

def iEnd (d : Direct) (n : Count) :=
  (B176.decline (.short "" .i .fem) (slot d n)).flatMap iJoin

def iText : Direct → Count → String
  | .nom,.sg => "iḥ" | .acc,.sg => "im"
  | _,.du => "ī" | .nom,.pl => "ayaḥ" | .acc,.pl => "īḥ"

-- coverage: 7.3.109 | short_i | The distinct nominative and accusative plural paths of the short feminine i stems give ayaḥ versus īḥ.
-- connects: Panini.Batch.B176 | Panini.Grammar.VowelJunction | short_i | Only jas supplies e to the internal expansion before a.
theorem short_i (d : Direct) (n : Count) : iEnd d n = [iText d n] := by
  cases d <;> cases n <;> rfl

inductive Kind where
  | shortI | long (s : B063.Stri) | a (g : Paradigm.Gender)
  deriving DecidableEq

structure Lexeme where
  body : String
  kind : Kind
  deriving DecidableEq

def Lexeme.stem (x : Lexeme) : String :=
  match x.kind with
  | .shortI => x.body ++ "i"
  | .long s => Feminine.stem x.body s
  | .a _ => x.body ++ "a"

def Lexeme.forms (x : Lexeme) (d : Direct) (n : Count) : List String :=
  match x.kind with
  | .shortI => (iEnd d n).map (x.body ++ ·)
  | .long s => Feminine.inflect x.body s d n
  | .a g => Paradigm.forms x.body g (Feminine.row d) (Feminine.column n)

theorem one_per_cell (x : Lexeme) (d : Direct) (n : Count) :
    (x.forms d n).length = 1 := by
  unfold Lexeme.forms
  cases x.kind with
  | shortI => rw [short_i]; rfl
  | long s => simp [Feminine.inflect_eq]
  | a g => rw [Paradigm.alternatives]; cases d <;> rfl

structure Tag where
  gender : Gender
  role : Option Role
  affix : Affix
  deriving DecidableEq, Repr

abbrev Entries := List (Tag × Lexeme)

def collect (g : Gender) (r : Option Role) (as : List Affix)
    (realize : Affix → List Lexeme) : Entries :=
  as.flatMap fun a => (realize a).map (⟨g,r,a⟩, ·)

theorem collected (g : Gender) (r : Option Role) (as : List Affix)
    (realize : Affix → List Lexeme) (t : Tag) (x : Lexeme) :
    (t,x) ∈ collect g r as realize ↔
      t.gender = g ∧ t.role = r ∧ t.affix ∈ as ∧ x ∈ realize t.affix := by
  cases t
  simp [collect, eq_comm, and_assoc, and_left_comm, and_comm]

def stems (es : Entries) : List (Tag × String) := es.map fun e => (e.1,e.2.stem)

def showCell (es : Entries) (d : Direct) (n : Count) : List (Tag × String) :=
  es.flatMap fun e => (e.2.forms d n).map (e.1, ·)

theorem no_cell_loss (es : Entries) (d : Direct) (n : Count) :
    (showCell es d n).map Prod.fst = es.map Prod.fst := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp (one_per_cell x.2 d n)
    simp only [showCell, List.flatMap_cons, List.map_append, hw, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact congrArg (List.cons x.1) ih

/-! ## Suffix-bearing stems

For nominal kta and lyuṭ we use ActionNoun's post-marker exponent
and actual affix analysis. Kta is used here only with seṭ jalp.
Handle the one ā + a junction in dhā + ana, and process the n of
ana or ani after forming its complete local left context. The separate
first member is outside that scan. For feminine lyuṭ the final marker
of the citation is still visible to the ṭit test after marker loss
has already operated on the *exponent*. Yuc has the same ana but
no ṭ. For ordinary short a here there are no further exceptions.
* https://avg-sanskrit.org/sutras/4-1-15.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

def femRoute (a : Affix) : B064.Route :=
  let tit := a == .lyut &&
    (ActionNoun.citation .lyut).getLast? == some (.c (.stop .retroflex .voiceless))
  B064.fromSuffix (if a = .lyut then "lyuṭ" else "yuc") tit

def extend (g : Gender) (a : Affix) (body : String) : List Lexeme :=
  match g with
  | .neuter => [⟨body,.a .neuter⟩]
  | .masculine => [⟨body,.a .masc⟩]
  | .feminine =>
    match femRoute a with
    | .ngip => [⟨body,.long .ngip⟩]
    | .tap => [⟨body,.long .tap⟩]
    | _ => []

-- coverage: 4.1.15 | same_ana | Final ṭ of lyuṭ gives feminine ī on this direct route while yuc gives ā on the very same short-a base.
-- connects: Panini.Derivation.ActionNoun | Panini.Batch.B064 | same_ana | Inspect the suffix citation for the feminine decision although both visible exponents are ana.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | same_ana | Ṭ-marker status determines a-loss versus ā coalescence.
theorem same_ana (body : String) :
    ActionNoun.exponent .lyut = B159.glideAffix true "yu".toList ∧
    (extend .feminine .lyut body).map Lexeme.stem = [body ++ "ī"] ∧
    (extend .feminine .yuc body).map Lexeme.stem = [body ++ "ā"] := by
  refine ⟨rfl,?_,rfl⟩
  change [Feminine.stem body .ngip] = _
  rw [Feminine.stem_eq]
  rfl

def beforeN (xs : List Char) : List Char :=
  match xs.reverse with
  | 'n' :: rest => rest.reverse ++ [B197.inPada rest.reverse]
  | _ => xs

def graded (raw : String) (a : ActionNoun.Suffix) : List Char :=
  B175.regular raw.toList .simple (ActionNoun.gradeInput a)

def link (ls rs : List Char) : List Char :=
  match ls.reverse, rs with
  | 'A' :: rest, 'a' :: after => B128.homogeneous rest.reverse .a .long .a .short after
  | _, _ => ls ++ rs

def spell (xs : List Char) : List String :=
  (Phonemes.slpToIAST? (String.mk xs)).toList

def thematic (raw : String) (a : ActionNoun.Suffix) : List String :=
  spell (beforeN ((link (graded raw a) (ActionNoun.exponent a)).dropLast))

def aForm (pre raw : String) (g : Gender) (a : Affix) : List Lexeme :=
  let bodies := match a with
    | .yuc => spell (beforeN (raw.toList ++ (B159.glideAffix true "yu".toList).dropLast))
    | .lyut => thematic raw .lyut
    | .kta => thematic raw .kta
    | _ => []
  bodies.flatMap fun body => extend g a (pre ++ body)

def talk := collect .neuter (some .action) (B054.regular .neuter .action false)
  (aForm "" "jalp" .neuter)

-- coverage: 3.3.114 | talking | Both neuter action alternatives on intransitive jalp survive through inflection.
-- coverage: 3.3.115 | talking | In the same case and number jalpanam contrasts with kta plus iṭ in jalpitam.
-- connects: Panini.Batch.B054 | Panini.Derivation.ActionNoun | talking | Apply the two earlier marker analyses and the actual placement of iṭ to the new root jalp.
theorem talking :
    showCell talk .nom .sg =
      [(⟨.neuter,some .action,.kta⟩,"jalpitam"),(⟨.neuter,some .action,.lyut⟩,"jalpanam")] := rfl

/-- A comparison of the two ana routes for sitting. No question about
other kta uses of ās is settled by this projection. -/
def sitting :=
  collect .feminine (some .action) (B054.feminine .aas) (aForm "" "As" .feminine) ++
  collect .neuter (some .action) ((B054.regular .neuter .action false).filter (· == .lyut))
    (aForm "" "As" .neuter)

-- coverage: 3.3.107 | sit | The feminine yuc action noun āsanā is distinct from neuter āsana before inflection.
-- connects: Panini.Batch.B054 | Panini.Derivation.Feminine | sit | The yuc route yields feminine āsanām, distinct from neuter āsanam under lyuṭ.
theorem sit :
    stems sitting = [(⟨.feminine,some .action,.yuc⟩,"āsanā"), (⟨.neuter,some .action,.lyut⟩,"āsana")] ∧
    showCell sitting .acc .sg =
      [(⟨.feminine,some .action,.yuc⟩,"āsanām"),(⟨.neuter,some .action,.lyut⟩,"āsanam")] :=
  ⟨rfl,rfl⟩

/-! ## What context contributes to a feminine derivative

For names, and where only the special context of 111 is queried, the
role tag is none. We impose no additional kāraka interpretation on those
readings. The comparison with a general action reading is explicit for
kṛ. Negative a- is supplied in its consonant-initial context. In the
following counts the three older alternatives retain their identities.
The śa and kyap allomorphs are supplied at kriy- and kṛty-.
* https://avg-sanskrit.org/sutras/3-3-112.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
-/

def ika (body : String) (a : Affix) : List Lexeme :=
  (RestrictedCompounds.ika body a).map fun x => ⟨x.dropRight 1,.long .tap⟩

inductive Speech where
  | ordinary | question | reply | curse | abuse
  deriving DecidableEq

def Speech.use : Speech → B054.Use
  | .ordinary => .ordinary | .question => .inquiry | .reply => .reply
  | .curse => .curse | .abuse => .insult

def krChoices (u : Speech) (negative : Bool) :=
  B054.contextual u.use negative (B054.feminine .kr)

def kForm (negative : Bool) (a : Affix) : List Lexeme :=
  let pre := if negative then "a" else ""
  let short (xs : List Char) := (spell xs).map fun s => Lexeme.mk (pre ++ s) .shortI
  match a with
  | .inj => short (B170.strengthen (.ordinary .nyit) "kf".toList)
  | .nvul =>
    (spell (B170.strengthen (.ordinary .nit) "kf".toList)).flatMap fun s => ika (pre ++ s) a
  | .sha => [⟨pre ++ "kriy",.long .tap⟩]
  | .kyap => [⟨pre ++ "kṛty",.long .tap⟩]
  | .ktin =>
    let ti : B175.Affix := {kind := .ardha, first := 't', rest := ['i'], mark := .kit}
    short (B175.regular "kf".toList .simple ti ++ [ti.first])
  | .ani =>
    let ani : B175.Affix := {kind := .ardha, first := 'a', rest := ['n','i']}
    short (beforeN (B175.regular "kf".toList .simple ani ++ ani.text.dropLast))
  | _ => []

def making (u : Speech) (negative : Bool) :=
  collect .feminine (some .action) (krChoices u negative) (kForm negative)

def labels (es : Entries) := es.map (fun e => e.1.affix)
def words (es : Entries) (d : Direct) (n : Count) := (showCell es d n).map Prod.snd

theorem choices_survive (u : Speech) (neg : Bool) :
    labels (making u neg) = krChoices u neg := by
  cases u <;> cases neg <;> rfl

-- coverage: 3.3.100 | dialogue | Three feminine kṛ alternatives remain in the ordinary accusative and survive both dialogue additions.
-- coverage: 3.3.110 | dialogue | Inquiry and reply independently add kārim and kārikām while preserving kriyām, kṛtyām and kṛtim.
-- connects: Panini.Batch.B054 | Panini.Batch.B170 | dialogue | The added iñ and ṇvul take the marked final grade ār, distinct from kit ktin.
-- connects: Panini.Derivation.RestrictedCompounds | Panini.Derivation.Feminine | dialogue | The pre-k i change in kārikā survives in the actually inflected accusative.
theorem dialogue :
    making .question false = making .reply false ∧
    words (making .question false) .acc .sg = ["kārim","kārikām","kriyām","kṛtyām","kṛtim"] ∧
    words (making .ordinary false) .acc .sg = ["kriyām","kṛtyām","kṛtim"] :=
  ⟨rfl,rfl,rfl⟩

-- coverage: 3.3.112 | curse_exact | Within the supplied kṛ readings only a negative imprecation yields akaraṇiḥ. Mere negation keeps akṛtiḥ among the older options.
-- connects: Panini.Batch.B054 | Panini.Batch.B197 | curse_exact | The contextual ani displaces the older choices and its dental nasal follows the r of guṇa across a.
theorem curse_exact (u : Speech) (neg : Bool) :
    (words (making u neg) .nom .sg = ["akaraṇiḥ"] ↔ u = .curse ∧ neg = true) ∧
    ("akṛtiḥ" ∈ words (making u neg) .nom .sg ↔ u ≠ .curse ∧ neg = true) := by
  cases u <;> cases neg <;> decide

/-- We ask only about the action and instrument readings of neuter karaṇa.
Both are compared with the same three feminine action nouns. -/
def kara (r : Role) :=
  if r = .action ∨ r = .instrument then
    collect .neuter (some r) (B054.regular .neuter r true) (aForm "" "kf" .neuter)
  else []

def doing := making .ordinary false ++ kara .action ++ kara .instrument

-- coverage: 3.3.117 | same_word | Neuter karaṇa expresses an instrument or an action with the same inflection in each direct cell.
-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | same_word | Role choice changes the analysis tag while leaving every direct form unchanged.
theorem same_word (d : Direct) (n : Count) :
    words (kara .instrument) d n = words (kara .action) d n ∧
    words (kara .instrument) d n =
      Paradigm.forms "karaṇ" .neuter (Feminine.row d) (Feminine.column n) := by
  cases d <;> cases n <;> exact ⟨rfl,rfl⟩

/-- Supplied disease bases immediately before the aka operation. This
tests the special offer only. In particular we do not derive śiro'rtiḥ. -/
def diseaseBase : B054.Illness → String
  | .pracchardi => "pracchard" | .pravaha => "pravāh"
  | .vicarca => "vicarc" | .headPain => "arti"

def disease (i : B054.Illness) (direct : Bool) :=
  collect .feminine none (B054.contextual (.illness i direct) false []) (ika (diseaseBase i))

def game (t : B054.Tree) (name : Bool) :=
  collect .feminine none (B054.contextual (.breaking t name) false [])
    (ika (RestrictedCompounds.treeName t ++ "bhañj"))

-- coverage: 3.3.108 | diseases | Direct naming and the head-pain exception exactly control realization of the three cited ṇvul feminines.
-- connects: Panini.Batch.B054 | Panini.Derivation.RestrictedCompounds | diseases | The special disease offer supplies the same aka-to-ikā path used for game names.
theorem diseases (i : B054.Illness) (direct : Bool) :
    (words (disease i direct) .nom .sg ≠ [] ↔ direct = true ∧ i ≠ .headPain) ∧
    ([B054.Illness.pracchardi,.pravaha,.vicarca].flatMap fun k =>
      words (disease k true) .nom .sg) = ["pracchardikā","pravāhikā","vicarcikā"] := by
  refine ⟨?_,rfl⟩
  cases i <;> cases direct <;> decide

-- coverage: 3.3.109 | games | Name status is necessary for these two breaking-game derivatives. The same affirmative input yields every direct cell.
theorem games (t : B054.Tree) (name : Bool) (d : Direct) (n : Count) :
    words (game t name) d n =
      if name then [RestrictedCompounds.treeName t ++ "bhañjik" ++ Feminine.tail .tap d n]
      else [] := by
  cases name
  · rfl
  · cases t <;> cases d <;> cases n <;> rfl

/-! ## One verbal base bhuj, different dependents and referents

Odana is supplied as an internal stem for the feminine examples.
In the action analysis, let ActionNoun test the compulsory compound
and its internal ending. The free branch returns only the head. In the
object analysis rāja- is supplied after internal edits and the plural
is masculine in agreement with śālayaḥ. Only the exceptional lyuṭ use
of 113 is queried. Rāja- is not an object giving the king pleasure.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.116.htm
-/

def consumption (e : B054.Encounter) (m : ActionNoun.Mode) :=
  collect .neuter (some .action) (ActionNoun.proposals (.rice e) m)
    (aForm (ActionNoun.left m) "Buj" .neuter)

def royal (x : B054.Referent) :=
  (B054.extension .eat x).toList.flatMap fun p =>
    collect .masculine (some p.2) [p.1] (aForm "rāja" "Buj" .masculine)

/-- Query just the extra ṇvuc route. Its ṇ marker has no vṛddhi
site in bhuj. The short internal u is eligible for guṇa. -/
def owed (u : B054.Use) :=
  let vu : B175.Affix := {kind := .ardha, first := 'a',rest := ['k','a']}
  let base := B170.strengthen (.ordinary .nit) "Buj".toList
  let bhoj := spell (B175.regular base .simple vu)
  match u with
  | .debt | .origin | .ordinary =>
    collect .feminine none (B054.contextual u false [])
      (fun (a : Affix) => if a = Affix.nvuc then bhoj.flatMap (fun s => ika ("odana" ++ s) a) else [])
  | _ => []

-- coverage: 3.3.111 | debt_origin | Expressly project the additional ṇvuc reading for both owing and the arising of an odana meal. The ordinary control has no such addition.
-- connects: Panini.Batch.B175 | Panini.Derivation.RestrictedCompounds | debt_origin | Internal guṇa of bhuj precedes feminine ikā in odanabhojikā.
theorem debt_origin :
    words (owed .debt) .acc .sg = ["odanabhojikām"] ∧
    words (owed .origin) .nom .sg = ["odanabhojikā"] ∧
    labels (owed .debt) = [.nvuc] ∧ owed .ordinary = [] := ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.3.113 | royal_object | An exceptional object-denoting lyuṭ yields rājabhojanāḥ in agreement with masculine plural śālayaḥ only on the king's rice reference.
-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | royal_object | The masculine object form has no B054.regular source. Only extension yields the noun for inflection.
theorem royal_object (x : B054.Referent) :
    B054.regular .masculine .object true = [] ∧
    showCell (royal x) .nom .pl =
      if x = .kingsRice then [(⟨.masculine,some .object,.lyut⟩,"rājabhojanāḥ")] else [] := by
  cases x <;> exact ⟨rfl,rfl⟩

def meal : Tag := ⟨.neuter,some .action,.lyut⟩

theorem consumption_eq (e : B054.Encounter) (m : ActionNoun.Mode) :
    consumption e m = if m = ActionNoun.route (.rice e) then
      [(meal,⟨ActionNoun.left m ++ "bhojan",.a .neuter⟩)] else [] := by
  rw [consumption, ← ActionNoun.proposals_preserved, ActionNoun.selection]
  split <;> rfl

-- coverage: 3.3.116 | consumption_exact | The compulsory compound and free head occupy complementary domains, characterized on arbitrary participant identities and encounters.
theorem consumption_exact (e : B054.Encounter) :
    let forced := e.dependent = .object ∧ e.contact = true ∧
      e.experiencer = e.agent ∧ e.result = .bodily
    showCell (consumption e .compound) .nom .sg =
      (if forced then [(meal,"odanabhojanam")] else []) ∧
    showCell (consumption e .free) .nom .sg =
      (if forced then [] else [(meal,"bhojanam")]) := by
  simp only [consumption_eq, ← ActionNoun.obligatory_iff]
  cases ActionNoun.route (.rice e) <;> exact ⟨rfl,rfl⟩

/-! ## Instruments and containers

These are the four examples of 117, with their lexical first members
already internal and the instrument examples understood descriptively.
The prepared śāt base and the preverb pra are supplied. For each key
we record the denoted role, not the role of its preceding noun. The
name switch asks if this lyuṭ route would survive B054's separate
masculine-name test. It makes no claim about actual names of tools.
-/

inductive Item where
  | fuelCutter | leafStripper | milkVessel | flourJar
  deriving DecidableEq

def Item.site : Item → B054.Site
  | .fuelCutter => ⟨"idhmapra","vraśc",.instrument⟩
  | .leafStripper => ⟨"palāśa","śāt",.instrument⟩
  | .milkVessel => ⟨"go","duh",.locus⟩
  | .flourJar => ⟨"saktu","dhā",.locus⟩

def Item.slp : Item → String
  | .fuelCutter => "vraSc" | .leafStripper => "SAt"
  | .milkVessel => "duh" | .flourJar => "DA"

def Item.gender : Item → Gender
  | .fuelCutter | .leafStripper => .masculine
  | .milkVessel | .flourJar => .feminine

def item (x : Item) (name : Bool := false) :=
  collect x.gender (some x.site.role) (B054.resolve x.site x.gender name .other true)
    (aForm x.site.left x.slp x.gender)

theorem site_sound (x : Item) : Phonemes.slpToIAST? x.slp = some x.site.root := by
  cases x <;> rfl

-- coverage: 3.3.117 | instruments_places | Two masculine instruments and two feminine loci produce distinct forms. The root duh gives doh before ana.
-- connects: Panini.Batch.B054 | Panini.Batch.B064 | instruments_places | The role and gender of each vessel support lyuṭ, whose ṭ selects feminine ṅīp.
-- connects: Panini.Batch.B175 | Panini.Derivation.Feminine | instruments_places | The internal u of duh gives o before ana and final a disappears before ī.
theorem instruments_places :
    showCell (item .fuelCutter) .nom .sg =
      [(⟨.masculine,some .instrument,.lyut⟩,"idhmapravraścanaḥ")] ∧
    showCell (item .leafStripper) .nom .sg =
      [(⟨.masculine,some .instrument,.lyut⟩,"palāśaśātanaḥ")] ∧
    showCell (item .milkVessel) .nom .sg =
      [(⟨.feminine,some .locus,.lyut⟩,"godohanī")] ∧
    showCell (item .flourJar) .nom .sg =
      [(⟨.feminine,some .locus,.lyut⟩,"saktudhānī")] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.3.118 | item_scope | The modeled masculine name branch removes lyuṭ on both instruments but does not govern the two feminine loci.
theorem item_scope (x : Item) (name : Bool) :
    labels (item x name) = if x.gender = .masculine ∧ name then [] else [.lyut] := by
  cases x <;> cases name <;> rfl

/-- The gate on uncompounded action words is inert here, even if
an object in the scene meets all four conditions for compounding. -/
theorem separate_condition (x : Item) (e : B054.Encounter) (joined : Bool) :
    labels (item x) = B054.permitted x.gender x.site.role true e joined := by
  have hr : x.site.role ≠ .action := by cases x <;> decide
  rw [(B054.otherReadingsUnchanged e _ _ true hr joined).1]
  cases x <;> rfl

def quantity : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

/-- Agreement is checked before taking the inverse. Here the whole
compound receives its ending. ActionNoun instead inflects the head and
attaches the left portion afterwards. -/
-- connects: Panini.Derivation.ActionNoun | Panini.Grammar.Paradigm | full_agreement | Both orders of inflecting bhojana and adding the licensed left member agree in all six direct cells.
theorem full_agreement (e : B054.Encounter) (m : ActionNoun.Mode) (d : Direct) (n : Count) :
    showCell (consumption e m) d n =
      (ActionNoun.derive (.rice e) m (Feminine.row d) (quantity n)).map
        (fun p => (meal,p.2)) := by
  rw [consumption_eq, ActionNoun.derive, ActionNoun.selection]
  split
  · cases m <;> cases d <;> cases n <;> rfl
  · rfl

/-! ## Recovery without a supplied role, gender or affix -/

def cells : List (Direct × Count) :=
  [(.nom,.sg),(.nom,.du),(.nom,.pl),(.acc,.sg),(.acc,.du),(.acc,.pl)]

def recover (es : Entries) (w : String) : List (Tag × Direct × Count) :=
  cells.flatMap fun c =>
    ((showCell es c.1 c.2).filter fun p => p.2 == w).map (fun p => (p.1,c))

theorem recover_iff (es : Entries) (w : String) (t : Tag) (d : Direct) (n : Count) :
    (t,d,n) ∈ recover es w ↔ (t,w) ∈ showCell es d n := by
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨_,_⟩,⟨h,rfl⟩,rfl,rfl⟩
    exact h
  · intro h
    have hc : (d,n) ∈ cells := by cases d <;> cases n <;> decide
    exact ⟨_,hc,(t,w),⟨h,rfl⟩,rfl,rfl⟩

theorem recover_path (es : Entries) (w : String) (t : Tag) (d : Direct) (n : Count) :
    (t,d,n) ∈ recover es w ↔ ∃ x, (t,x) ∈ es ∧ w ∈ x.forms d n := by
  rw [recover_iff]
  simp [showCell, Prod.exists]
  constructor
  · rintro ⟨a,b,h,hb,rfl⟩
    exact ⟨b,h,hb⟩
  · rintro ⟨x,h,hx⟩
    exact ⟨t,x,h,hx,rfl⟩

/-- The first ambiguity is in denotation alone at a fixed case and
number. The second is between two suffixes and two genders. -/
theorem unresolved :
    recover doing "karaṇam" =
      [(⟨.neuter,some .action,.lyut⟩,.nom,.sg),
       (⟨.neuter,some .instrument,.lyut⟩,.nom,.sg),
       (⟨.neuter,some .action,.lyut⟩,.acc,.sg),
       (⟨.neuter,some .instrument,.lyut⟩,.acc,.sg)] ∧
    recover sitting "āsane" =
      [(⟨.feminine,some .action,.yuc⟩,.nom,.du),
       (⟨.neuter,some .action,.lyut⟩,.nom,.du),
       (⟨.feminine,some .action,.yuc⟩,.acc,.du),
       (⟨.neuter,some .action,.lyut⟩,.acc,.du)] :=
  ⟨rfl,rfl⟩

theorem boundaries :
    recover (making .question false) "kārim" =
      [(⟨.feminine,some .action,.inj⟩,.acc,.sg)] ∧
    recover (making .ordinary false) "kārim" = [] ∧
    recover (item .milkVessel) "godohanyau" =
      [(⟨.feminine,some .locus,.lyut⟩,.nom,.du),
       (⟨.feminine,some .locus,.lyut⟩,.acc,.du)] ∧
    recover (item .milkVessel) "godohanā" = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Search across uses of bhuj, even if the specific construction
is unknown. Only the action uses consult the supplied encounter. -/
inductive Food where
  | action (mode : ActionNoun.Mode)
  | king | debt | arising
  deriving DecidableEq

def Food.entries (e : B054.Encounter) : Food → Entries
  | .action m => consumption e m
  | .king => royal .kingsRice
  | .debt => owed .debt
  | .arising => owed .origin

def contexts : List Food := [.action .free,.action .compound,.king,.debt,.arising]

def readFood (e : B054.Encounter) (w : String) : List (Food × Tag × Direct × Count) :=
  contexts.flatMap fun q => (recover (q.entries e) w).map (q, ·)

theorem food_iff (e : B054.Encounter) (w : String) (q : Food) (t : Tag)
    (d : Direct) (n : Count) :
    (q,t,d,n) ∈ readFood e w ↔ (t,w) ∈ showCell (q.entries e) d n := by
  have h : q ∈ contexts := by
    cases q with
    | action m => cases m <;> decide
    | _ => decide
  simp [readFood, h, recover_iff]

theorem contact_recovered (e : B054.Encounter) :
    ((.action .compound,meal,.nom,.sg) ∈ readFood e "odanabhojanam" ↔
      e.dependent = .object ∧ e.contact = true ∧ e.experiencer = e.agent ∧
      e.result = .bodily) ∧
    ((.action .free,meal,.nom,.sg) ∈ readFood e "bhojanam" ↔
      e.dependent ≠ .object ∨ e.contact = false ∨ e.experiencer ≠ e.agent ∨
      e.result ≠ .bodily) := by
  simp only [food_iff, Food.entries, (consumption_exact e).1, (consumption_exact e).2]
  by_cases hd : e.dependent = .object <;> by_cases he : e.experiencer = e.agent <;>
    cases hc : e.contact <;> simp [hd, he, hc]

theorem food_readings (e : B054.Encounter) :
    (.debt,⟨.feminine,none,.nvuc⟩,.acc,.sg) ∈ readFood e "odanabhojikām" ∧
    (.arising,⟨.feminine,none,.nvuc⟩,.nom,.sg) ∈ readFood e "odanabhojikā" ∧
    (.king,⟨.masculine,some .object,.lyut⟩,.nom,.pl) ∈ readFood e "rājabhojanāḥ" ∧
    (.king,meal,.nom,.sg) ∉ readFood e "rājabhojanam" ∧
    (.action .compound,meal,.nom,.sg) ∉ readFood e "rājabhojanam" := by
  simp only [food_iff, Food.entries, (consumption_exact e).1]
  split <;> decide

end Panini.Derivation.NeuterActions
