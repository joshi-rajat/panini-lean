import Panini.Derivation.ItAugment
import Panini.Derivation.Tense
import Panini.Derivation.PastSpeech
import Panini.Batch.B008
import Panini.Batch.B155
import Panini.Batch.B159
import Panini.Batch.B168
import Panini.Batch.B174
import Panini.Batch.B194
import Panini.Batch.B195
import Panini.Batch.B199
import Panini.Grammar.Phonemes

/-!
# Liṅ and the competition between jhi and jus

We compute the two complete *pac* grids in agentive use, preserving
the two padas as analyses. The padas are supplied, without deciding
who benefits from cooking. The register is ordinary. The choice between
request and blessing comes before this module. We retain the marked
ending and the accent feature of the augment but print unaccented forms
at pause. The same jus computation is then used with selected non-liṅ
origins. The two opinions in the imperfect are separate inputs.

Kāśikā 3.4.102–112, the dual and singular controls on suṭ, and the
grid for the ubhayapada root pac. Person names third, second and first
correspond to prathama, madhyama and uttama respectively.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.107.htm
* https://sanskritvidya.com/dhatu/pac
-/

namespace Panini.Derivation.LingEndings

open Batch Grammar
open B062 (Sense)
open B063 (Pada Person Count Slot Tradition)
abbrev Sounds := List Char

def sense : Sense → B063.Sense
  | .potential => .injunction | .benediction => .blessing

def pada : Pada → B062.Pada
  | .parasmai => .para | .atmane => .atma

def person : Person → B062.Person
  | .third => .prathama | .second => .madhyama | .first => .uttama

def early (m : Sense) (s : Slot) :=
  B062.ling m (pada s.pada) (person s.person) (Tense.number62 s.count)

def ending (t : Tradition) (m : Sense) (s : Slot) :=
  B063.substitute t (.ling (sense m)) s

def classes (t : Tradition) (m : Sense) (s : Slot) :=
  B063.classes .ordinary (B063.personal t (.ling (sense m)) s)

-- coverage: 3.4.108 | jus_iff | The one active third plural coordinate takes jus under either reading and opinion. The middle third plural does not.
-- connects: Panini.Batch.B063 | Panini.Derivation.Tense | jus_iff | Extend the earlier third-person substitution to all eighteen slots, with exact agreement on the original projection.
theorem jus_iff (t : Tradition) (m : Sense) (s : Slot) (n : Count) :
    (ending t m s = .jus ↔ s = B063.jhi) ∧
    ending t m (Tense.slot n) = Tense.lingEnd n m := by
  refine ⟨B063.lingJus t (sense m) s, ?_⟩
  cases m <;> cases n <;> rfl

-- coverage: 3.4.103 | contrast | The yās augment is marked high and the ordinary active ending ṅit on every slot. Only the ordinary grid is sārvadhātuka.
-- coverage: 3.4.104 | contrast | The active benedictive remains high on its augment but changes to kit, with no such marker assignment to the middle.
-- coverage: 3.4.116 | contrast | The liṅ of blessing is ārdhadhātuka, including the replaced ending jus.
-- connects: Panini.Batch.B062 | Panini.Batch.B063 | contrast | The same early sounds support distinct marker and affix-class combinations even though the choice of jus is unchanged.
theorem contrast (t : Tradition) (s : Slot) :
    (early .potential s).sounds = (early .benediction s).sounds ∧
    (early .potential s).affixMark = (if s.pada = .parasmai then some .ng else none) ∧
    (early .benediction s).affixMark = (if s.pada = .parasmai then some .k else none) ∧
    (early .potential s).highAugment = (s.pada == .parasmai) ∧
    (early .benediction s).highAugment = (s.pada == .parasmai) ∧
    classes t .potential s = [.sarvadhatuka] ∧
    classes t .benediction s = [.ardhadhatuka] ∧
    ending t .potential s = ending t .benediction s := by
  rcases s with ⟨d,p,n⟩
  cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The j of jus is an initial marker, the final s belongs to a
vibhakti. Retain the u and s in the shared SLP1 exponent. -/
def jus : Sounds :=
  let js := B008.surface (.affix false true)
    [.c (.stop .palatal .voiced), B008.oral .u, .c .s]
  js.filterMap fun
    | .v .u _ false => some 'u'
    | .c .s => some 's'
    | _ => none

def segment (t : Tradition) (m : Sense) (s : Slot) : Sounds :=
  let e := early m s
  e.augment.map ItAugment.code ++ match ending t m s with
    | .original _ => e.body.map ItAugment.code
    | .jus => jus

-- coverage: 1.3.4 | exponent | The final s of the inflectional replacement jus survives marker loss.
-- connects: Panini.Batch.B008 | Panini.Batch.B062 | exponent | After replacing the ending, us follows the full yās augment, which is outside the replacement.
theorem exponent (t : Tradition) (m : Sense) (s : Slot) :
    jus = "us".toList ∧ segment t m s =
      if s = B063.jhi then "yAsus".toList else (early m s).sounds.map ItAugment.code := by
  refine ⟨rfl,?_⟩
  by_cases h : s = B063.jhi
  · subst s
    cases m <;> rfl
  · rw [if_neg h,segment, ending,B063.preservesOtherSlots _ _ _ h]
    simp [B062.Optative.sounds]

def kind (m : Sense) (s : Slot) : B168.Ending :=
  if classes .others m s = [.sarvadhatuka] then .optative else .benedictive

def stems (m : Sense) (s : Slot) : List String :=
  if classes .others m s = [.sarvadhatuka] then
    (B035.vikarana .bhvadi "pac" none .ordinary (.sarva .kartari)).map B035.Stage.join
  else ["pac"]

def localEnding (m : Sense) (s : Slot) (base : String) : Sounds :=
  B168.processEnding base.toList (kind m s) (segment .others m s)

-- connects: Panini.Batch.B063 | Panini.Batch.B035 | stem_contrast | Only ordinary liṅ invokes the kartari bhvādi śap branch, active or middle.
theorem stem_contrast (s : Slot) :
    stems .potential s = ["paca"] ∧ stems .benediction s = ["pac"] :=
  ⟨rfl,rfl⟩

-- coverage: 7.2.79 | deletion | Exactly the ordinary grid undergoes the nonfinal s pass, whose input includes the new us.
-- connects: Panini.Batch.B063 | Panini.Batch.B168 | deletion | The ending class determines loss of the earlier s and preservation of the final s of jus.
theorem deletion (s : Slot) :
    B168.firstPass (kind .potential s) (segment .others .potential s) =
      B168.deleteS (segment .others .potential s) ∧
    B168.firstPass (kind .benediction s) (segment .others .benediction s) =
      segment .others .benediction s ∧
    localEnding .potential B063.jhi "paca" = "iyus".toList ∧
    localEnding .benediction B063.jhi "pac" = "yAsus".toList :=
  ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.4.102 | middle | Both middle readings supply sīy. Ordinary liṅ loses the nonfinal s whereas benedictive liṅ retains it.
-- coverage: 3.4.105 | middle | Whole jha becomes ran in both third plurals, distinguished from the active jus route.
-- coverage: 3.4.106 | middle | Whole iṭ gives a in first singular. The i of vahi and mahi survives.
-- coverage: 3.4.107 | middle | Suṭ precedes t and th within both middle duals, and survives only in the benedictive.
-- connects: Panini.Batch.B062 | Panini.Batch.B168 | middle | Follow each middle replacement and the internal suṭ through nonfinal s deletion.
theorem middle (m : Sense) :
    let atma (p : Person) (n : Count) := segment .others m ⟨.atmane,p,n⟩
    atma .third .pl = "sIyran".toList ∧ atma .first .sg = "sIya".toList ∧
    atma .first .du = "sIyvahi".toList ∧ atma .first .pl = "sIymahi".toList ∧
    atma .third .du = "sIyAstAm".toList ∧ atma .second .du = "sIyAsTAm".toList ∧
    localEnding m ⟨.atmane,.third,.du⟩ "paca" =
      (if m = .potential then "IyAtAm" else "sIyAstAm").toList ∧
    localEnding m ⟨.atmane,.second,.du⟩ "paca" =
      (if m = .potential then "IyATAm" else "sIyAsTAm").toList := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Final contacts for pac

Use the supplied aniṭ reading before sīyuṭ, and apply the 6.1.66
glide test at the internal seam after iy or īy. For the benedictive
active singular use the two successive 8.2.29 sites illustrated by
bhūyāt. In the dual the second site is internal and the st survives.
The same treatment is applied to the second-person active t forms.
* https://ashtadhyayi.com/sutraani/ssk394
* https://ashtadhyayi.com/sutraani/plsk361
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
-/

def glide (rest : Sounds) :=
  let next := (rest.head?.bind Phonemes.readChar?).toList.map Phonemes.to126
  (B126.glideResidue (.p .y) next).map (fun p => B175.code p.radical) ++ rest

def dropY : Sounds → Sounds
  | 'i' :: 'y' :: rest => 'i' :: glide rest
  | 'I' :: 'y' :: rest => 'I' :: glide rest
  | 's' :: 'I' :: 'y' :: rest => 's' :: 'I' :: glide rest
  | xs => xs

def spell (xs : Sounds) := (Phonemes.slpToIAST? (String.mk xs)).toList

def regular (base : String) (xs : Sounds) : List String :=
  match base.toList.reverse, xs with
  | 'a' :: pre, i :: tail =>
    let joint := match i with
      | 'i' => B127.alternatives (.internal .short) (.plain .i)
      | 'I' => B127.alternatives (.internal .short) (.plain .ii)
      | _ => []
    joint.flatMap fun v => spell (pre.reverse ++ v.toList ++ tail)
  | _, _ => []

def cutS (xs : B186.Form) (e : B186.Edge) : Sounds :=
  (B186.clusterLopa xs e).map (fun p => B175.code p.base)

def activeBlessing : Sounds → Sounds
  | 'y' :: 'A' :: 's' :: 's' :: 't' :: after =>
    let beforeT := cutS [.basic .s,.basic .s] (.suffix (.basic .t))
    let cluster := if after.isEmpty && beforeT == ['s'] then
        cutS [.basic .s,.basic .t] .padaEnd
      else beforeT ++ ['t']
    ['y','A'] ++ cluster ++ after
  | ['y','A','s','s'] => ['y','A'] ++ cutS [.basic .s,.basic .s] .padaEnd
  | xs => xs

-- coverage: 8.2.29 | two_sites | The first s of ss is lost before t, then the remaining s of st at word end only.
-- connects: Panini.Batch.B062 | Panini.Batch.B186 | two_sites | Both yāsuṭ and suṭ contribute s before t. In the third dual the second survives.
theorem two_sites :
    let e (n : Count) := localEnding .benediction ⟨.parasmai,.third,n⟩ "pac"
    e .sg = "yAsst".toList ∧ e .du = "yAsstAm".toList ∧
    activeBlessing (e .sg) = "yAt".toList ∧
    activeBlessing (e .du) = "yAstAm".toList :=
  ⟨rfl,rfl,rfl,rfl⟩

def sAfter (x next : Sound) : Sound :=
  (B194.internal .affix [.sound x] [.sound next]).pick false

def agree (x : Sound) (rank : B199.Rank) : Sounds :=
  let pair := B199.contact .internal (if x = .«ṣ» then .retroflex else .dental)
    .sib .dental (.stop rank)
  [B175.code pair.1, B175.code pair.2]

/-- In the two internal dual clusters the immediately preceding vowel
is ā, while the exposed s of the two singulars follows ī. Neither is
a final s. The projection to short i preserves iṇ membership. -/
def afterLongI : Sounds → Sounds
  | 's' :: 't' :: rest => agree (sAfter .i .t) .first ++ rest
  | 's' :: 'T' :: rest => agree (sAfter .i .th) .second ++ rest
  | xs => xs

def middleBlessing (base : String) (xs : Sounds) : List String :=
  match base.toList.reverse,xs with
  | last :: pre, 's' :: 'I' :: after =>
    (B187.finals (B187.verb base) ⟨pre.reverse,last,xs⟩).flatMap fun k =>
      if k = 'k' then
        let s := B175.code (sAfter .k .i)
        if after = "Dvam".toList && s == 'z' then
          (B195.dhForms "k" .sidhvam false).map (String.mk (pre.reverse ++ [k]) ++ ·)
        else spell (pre.reverse ++ [k,s,'I'] ++ afterLongI after)
      else []
  | _,_ => []

def complete (m : Sense) (s : Slot) (base : String) :=
  let xs := dropY (localEnding m s base)
  match m, s.pada with
  | .potential, _ => regular base xs
  | .benediction,.parasmai => spell (base.toList ++ activeBlessing xs)
  | .benediction,.atmane => middleBlessing base xs

def pac (m : Sense) (s : Slot) : List String :=
  (stems m s).flatMap fun base => (complete m s base).flatMap Paradigm.pause

def row (m : Sense) (d : Pada) (p : Person) :=
  [Count.sg,.du,.pl].map fun n => pac m ⟨d,p,n⟩

def grid (m : Sense) (d : Pada) :=
  [Person.third,.second,.first].map (row m d)

-- coverage: 7.2.80 | optative | All nine active iy outcomes and all nine middle outcomes with ī in the ordinary pac optative.
-- coverage: 6.1.66 | optative | In each pada the glide survives before vowels and falls before consonants on the supplied liṅ seams.
-- connects: Panini.Batch.B168 | Panini.Batch.B126 | optative | The iy and īy sequences obtained after s loss feed the val test.
theorem optative :
    grid .potential .parasmai =
      [[["pacet","paced"],["pacetām"],["paceyuḥ"]],
       [["paceḥ"],["pacetam"],["paceta"]],
       [["paceyam"],["paceva"],["pacema"]]] ∧
    grid .potential .atmane =
      [[["paceta"],["paceyātām"],["paceran"]],
       [["pacethāḥ"],["paceyāthām"],["pacedhvam"]],
       [["paceya"],["pacevahi"],["pacemahi"]]] :=
  ⟨rfl,rfl⟩

-- coverage: 8.2.30 | benediction | The middle sīyuṭ supplies jhal for c to k, in contrast to active yāsuṭ.
-- coverage: 8.3.59 | benediction | The first s after k becomes ṣ throughout, the suṭ s after ī in the singular also does.
-- coverage: 8.4.41 | benediction | The singular ṭ and ṭh after ṣ contrast with dental t and th after the dual ā-s.
-- connects: Panini.Batch.B187 | Panini.Batch.B194 | benediction | The k from pac is a trigger for initial s of sīyuṭ in all nine middle slots.
-- connects: Panini.Batch.B194 | Panini.Batch.B199 | benediction | The second retroflexion feeds the two singular dental contacts.
-- connects: Panini.Batch.B194 | Panini.Batch.B195 | benediction | In pakṣīdhvam the k licenses ṣ yet lies outside the iṇ trigger for ḍh.
theorem benediction :
    grid .benediction .parasmai =
      [[["pacyāt","pacyād"],["pacyāstām"],["pacyāsuḥ"]],
       [["pacyāḥ"],["pacyāstam"],["pacyāsta"]],
       [["pacyāsam"],["pacyāsva"],["pacyāsma"]]] ∧
    grid .benediction .atmane =
      [[["pakṣīṣṭa"],["pakṣīyāstām"],["pakṣīran"]],
       [["pakṣīṣṭhāḥ"],["pakṣīyāsthām"],["pakṣīdhvam"]],
       [["pakṣīya"],["pakṣīvahi"],["pakṣīmahi"]]] :=
  ⟨rfl,rfl⟩

/-! ## Other occurrences of jus

Contrast the same third plural slot of laṅ and luṅ. Take the
abhyasta analysis of jāgṛ, the infix history and the kār grade
before audible sic as inputs. For the imperfect, yā, vā and dviṣ
are immediately adjacent after śap-luk. On the unaltered jhi route
the secondary ending Jh develops ant, whose final cluster loses t.
On the jus route a nonfinal ā before us takes pararūpa. All ordinary
past inputs here are outside prohibitions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.83.htm
-/

inductive Past where
  | kr | da | dha | stha | bhu | jagr | vid | ya | va | dvis | pac
  deriving DecidableEq, Repr

def Past.stem : Past → String
  | .kr => "kār" | .da => "dā" | .dha => "dhā" | .stha => "sthā"
  | .bhu => "bhū" | .jagr => "jāgṛ" | .vid => "vid" | .ya => "yā"
  | .va => "vā" | .dvis => "dviṣ"
  | .pac => (B035.regular .bhvadi "pac").join

def Past.origin (p : Past) : B063.Origin :=
  match p with
  | .kr => .lung p.stem .audible
  | .da | .dha | .stha | .bhu => .lung p.stem .luk
  | .jagr => .lang (.abhyasta p.stem)
  | .pac => .lang .interveningShap
  | _ => .lang (.direct p.stem)

def Past.label (p : Past) : B154.Lakara :=
  match p.origin with
  | .lung .. => .lun
  | _ => .lan

def selected (t : Tradition) (p : Past) :=
  B063.substitute t p.origin B063.jhi

/-- Only the third plural active is in the domain of these two helpers. -/
def withJus (p : Past) : List String :=
  let base := p.stem
  match base.toList.reverse, jus with
  | 'ā' :: rest, ['u','s'] =>
    (B127.alternatives (.internal .long) .us).map fun u => String.mk rest.reverse ++ u ++ "s"
  | 'ṛ' :: rest, us =>
    [B174.change ⟨String.mk rest.reverse,'ṛ',""⟩ {affix := .jus} ++ String.mk us]
  | 'r' :: _, us =>
    let sic := sAfter .r .u
    (spell [B175.code sic]).map (fun z => base ++ z ++ String.mk us)
  | _, us => [base ++ String.mk us]

def ant := B159.jhEdit (.simple []) ((B062.secondary .para .prathama .pl).map ItAugment.code)

def withJh (p : Past) : List String :=
  match ant with
  | ['a','n','t'] =>
    let n := (B186.padaLopa [.basic .n,.basic .t]).map (fun x => B175.code x.base)
    match p.stem.toList.reverse with
    | 'ā' :: rest => VowelJunction.surfaces (String.mk rest.reverse) .internal false .aa .a (String.mk n)
    | 'a' :: rest =>
      (B127.alternatives (.internal .short) (.plain .a)).map
        fun v => String.mk rest.reverse ++ v ++ String.mk n
    | _ =>
      if p = .bhu then
        (B155.rootStem .ordinary .verbal [] ['B'] .uu .lung ant).flatMap fun xs =>
          spell (xs ++ 'a' :: n)
      else [p.stem ++ "a" ++ String.mk n]
  | _ => []

def past (t : Tradition) (p : Past) : List String :=
  let base := match selected t p with
    | .jus => withJus p
    | .original _ => withJh p
  base.flatMap fun b => Paradigm.pause (PastSpeech.augmented b p.label)

-- coverage: 3.4.109 | environments | Audible sic, abhyasta jāgṛ and directly adjacent vid take jus. Interposed śap in apacan leaves jhi.
-- coverage: 7.3.83 | environments | Jāgṛ takes guṇa before plain jus on its supplied abhyasta reading.
-- connects: Panini.Batch.B063 | Panini.Batch.B174 | environments | A non-liṅ jus feeds guṇa of final ṛ in ajāgaruḥ.
theorem environments (t : Tradition) :
    [Past.kr,.jagr,.vid,.pac].flatMap (past t) = ["akārṣuḥ","ajāgaruḥ","aviduḥ","apacan"] ∧
    ant = "ant".toList := by
  cases t <;> exact ⟨rfl,rfl⟩

-- coverage: 3.4.110 | after_luk | On these four sic-luk inputs exposed ā gives jus while bhū continues to the ant route.
-- coverage: 6.1.96 | after_luk | Ā disappears before us in aduḥ, adhuḥ and asthuḥ.
-- coverage: 6.4.88 | after_luk | In abhūvan, retained jhi supplies a vowel after expansion and triggers vuk.
-- connects: Panini.Batch.B063 | Panini.Batch.B127 | after_luk | The jus outcome supplies us rather than a plain initial u.
-- connects: Panini.Batch.B159 | Panini.Batch.B155 | after_luk | The actual ant replacement acts as vowel-initial input after bhū.
theorem after_luk (t : Tradition) :
    [Past.da,.dha,.stha,.bhu].flatMap (past t) = ["aduḥ","adhuḥ","asthuḥ","abhūvan"] := by
  cases t <;> rfl

-- coverage: 3.4.111 | schools | Direct ā in laṅ gives ayuḥ and avuḥ only in Śākaṭāyana's analysis, otherwise ayān and avān.
-- coverage: 3.4.112 | schools | With dviṣ the same school distinction separates adviṣuḥ from adviṣan.
-- connects: Panini.Batch.B063 | Panini.Batch.B186 | schools | Only the non-jus route undergoes final nt reduction after expansion of the surviving jh.
theorem schools :
    [Past.ya,.va,.dvis].flatMap (past .sakatayana) = ["ayuḥ","avuḥ","adviṣuḥ"] ∧
    [Past.ya,.va,.dvis].flatMap (past .others) = ["ayān","avān","adviṣan"] :=
  ⟨rfl,rfl⟩

theorem school_iff (p : Past) :
    past .sakatayana p ≠ past .others p ↔ p = .ya ∨ p = .va ∨ p = .dvis := by
  cases p <;> decide

/-! ## Why the two active markers matter

Jāgṛ has a special grade license excluding ṅit but admitting ordinary
kit. For the third singular use the supplied direct adādi analysis.
The new k marker and the ārdhadhātuka class are read independently.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.85.htm
-/

def marker : Option B062.Mark → B175.ItMark
  | some .ng => .ngit | some .k => .kit | none => .free

def jagrHost (m : Sense) : B175.Affix :=
  let s := Tense.slot .sg
  let raw := segment .others m s
  {kind := if classes .others m s = [.sarvadhatuka] then .sarvaTin else .ardha
   pit := true
   mark := marker (early m s).affixMark
   first := raw.headD 'y', rest := raw.tail}

def jagr (m : Sense) :=
  let xs := B175.regular "jAgf".toList .repeated (jagrHost m)
  let ys := localEnding m (Tense.slot .sg) (String.mk xs)
  (spell (xs ++ if m = .benediction then activeBlessing ys else ys)).flatMap Paradigm.pause

-- coverage: 7.3.85 | jagr_contrast | The special jāgṛ license excludes ṅit yet admits ordinary kit and thus yields jāgaryāt beside optative jāgṛyāt.
-- connects: Panini.Batch.B062 | Panini.Batch.B175 | jagr_contrast | The marker of the substituted affix has a visible consequence on the same stem. Imposing ṅ on the blessing removes this special license.
theorem jagr_contrast :
    (jagrHost .potential).text = (jagrHost .benediction).text ∧
    B175.jagrLicense "jAgf".toList (jagrHost .benediction) = true ∧
    B175.jagrLicense "jAgf".toList {(jagrHost .benediction) with mark := .ngit} = false ∧
    jagr .potential = ["jāgṛyāt","jāgṛyād"] ∧
    jagr .benediction = ["jāgaryāt","jāgaryād"] := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## Recover the sense and slot, or the opinion and past analysis -/

def slots : List Slot :=
  [Pada.parasmai,.atmane].flatMap fun d =>
    [Person.third,.second,.first].flatMap fun p =>
      [Count.sg,.du,.pl].map (Slot.mk d p)

def analyze (w : String) : List (Sense × Slot) :=
  [Sense.potential,.benediction].flatMap fun m =>
    (slots.filter fun s => (pac m s).contains w).map (m, ·)

theorem analyze_iff (w : String) (m : Sense) (s : Slot) :
    (m,s) ∈ analyze w ↔ w ∈ pac m s := by
  have hm : m ∈ [Sense.potential,.benediction] := by cases m <;> decide
  have hs : s ∈ slots := by
    rcases s with ⟨d,p,n⟩
    cases d <;> cases p <;> cases n <;> decide
  unfold analyze
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨_,h⟩,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,hm,_,⟨hs,h⟩,rfl,rfl⟩

def observations :=
  (grid .potential .parasmai ++ grid .potential .atmane ++
   grid .benediction .parasmai ++ grid .benediction .atmane).flatten.flatten

theorem inventory_iff (w : String) :
    w ∈ observations ↔ ∃ m s, (m,s) ∈ analyze w := by
  have he : observations =
      [Sense.potential,.benediction].flatMap (fun m => slots.flatMap (pac m)) := rfl
  rw [he]
  simp only [List.mem_flatMap, analyze_iff]
  constructor
  · rintro ⟨m,_,s,_,h⟩
    exact ⟨m,s,h⟩
  · rintro ⟨m,s,h⟩
    have hs : s ∈ slots := by
      rcases s with ⟨d,p,n⟩
      cases d <;> cases p <;> cases n <;> decide
    exact ⟨m,by cases m <;> decide,s,hs,h⟩

theorem one_collision :
    observations.length = 38 ∧ (observations.erase "paceta").Nodup ∧
    "paceta" ∈ observations.erase "paceta" := by
  rw [observations,optative.1,optative.2,benediction.1,benediction.2]
  decide +kernel

theorem ambiguous :
    analyze "paceta" =
      [(.potential,⟨.parasmai,.second,.pl⟩),(.potential,⟨.atmane,.third,.sg⟩)] := rfl

def pastBases : List Past :=
  [.kr,.da,.dha,.stha,.bhu,.jagr,.vid,.ya,.va,.dvis,.pac]

def recoverPast (w : String) : List (Tradition × Past) :=
  [Tradition.sakatayana,.others].flatMap fun t =>
    (pastBases.filter fun p => (past t p).contains w).map (t, ·)

theorem past_iff (w : String) (t : Tradition) (p : Past) :
    (t,p) ∈ recoverPast w ↔ w ∈ past t p := by
  have ht : t ∈ [Tradition.sakatayana,.others] := by cases t <;> decide
  have hp : p ∈ pastBases := by cases p <;> decide
  unfold recoverPast
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨_,h⟩,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,ht,_,⟨hp,h⟩,rfl,rfl⟩

theorem past_diagnostics :
    recoverPast "adviṣuḥ" = [(.sakatayana,.dvis)] ∧
    recoverPast "adviṣan" = [(.others,.dvis)] ∧
    recoverPast "aviduḥ" = [(.sakatayana,.vid),(.others,.vid)] ∧
    recoverPast "avidan" = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Derivation.LingEndings
