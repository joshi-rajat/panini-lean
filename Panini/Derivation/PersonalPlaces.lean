import Panini.Batch.B064
import Panini.Batch.B079
import Panini.Batch.B080
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B169
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B197
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction
import Panini.Derivation.Feminine

/-!
# Personal and spatial śaiṣika adjectives, 4.3.1–10

Kāśikā with the source examples and the supplement for other compounds
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
The commentaries on 4.3.1–3 explicitly include dual possessors with
the plural in yuṣmadīya and yauṣmākīṇa, etc. We extend B079's two
classes to dual reference on that reading.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.3.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.98.htm
The priority of para and avara in ordinary directional use
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.5.htm

Each source presupposes a compatible residual sense. The personal branch
takes the possessive paraphrase. Person and number here describe the owner.
The adjective's own case, number and agreement are independent inputs.
For the spatial sample we presuppose a licensed sense such as presence
in a place. Only the indicated pairs of readings are compared. We take
4.3.7 on pūrva and dakṣiṇa. No priority is assumed for the intersection
of 4.3.5 with 4.3.7. Inflection uses ordinary unaccented citation at pause,
with a separate experiment on feminine māmaka at the end.
-/

namespace Panini.Derivation.PersonalPlaces

open Panini.Batch Panini.Grammar
open B063 (Case Count)
open B079 (Division)

inductive Owner where
  | hearer | speaker
  deriving Repr, DecidableEq

def Owner.person : Owner → B169.Person
  | .hearer => .hearer | .speaker => .speaker

def refs : Count → B169.Count
  | .sg => .sg | .du => .du | .pl => .pl

def group : Count → B079.Number
  | .sg => .singular | .du | .pl => .plural

def possessor (p : Owner) (n : Count) : String :=
  B169.decline .ordinary p.person .gen (refs n)

inductive Named where
  | para | avara | adhama | uttama
  deriving Repr, DecidableEq

def Named.first : Named → String
  | .para => "para" | .avara => "avara" | .adhama => "aDama" | .uttama => "uttama"

inductive Direction where
  | east | south
  deriving Repr, DecidableEq

def Direction.first : Direction → String
  | .east => "pUrva" | .south => "dakziRa"

inductive Source where
  | personal (owner : Owner) (referents : Count)
  | half
  | named (x : Named)
  | directional (x : Direction) (division : Division)
  | gautamaHalf
  | middle (fitting : Bool)
  | island (coastal human : Bool)
  deriving Repr, DecidableEq

inductive Suffix where
  | an | anj | cha | khanj | vun | yat | thanj | ma | a | yanj
  deriving Repr, DecidableEq

def from79 : B079.Affix → Suffix
  | .aN => .an | .aY => .anj | .vuY => .vun | .Ca => .cha
  | .KaY => .khanj | .yat => .yat | .WaY => .thanj

def from80 : B080.Affix → Option Suffix
  | .ma => some .ma | .a => some .a | .aN => some .an
  | .yaJ => some .yanj | .vuJ => some .vun | _ => none

structure Plan where
  prepared : String
  suffix : Suffix
  deriving Repr, DecidableEq

/-- The only IAST letter needing recoding in these ungraded pronouns is ṣ. -/
def pronounCode (w : String) := String.mk (w.toList.map fun c => if c = 'ṣ' then 'z' else c)

def personal (p : Owner) (n : Count) : List Plan :=
  let input := pronounCode (String.mk (B169.original p.person))
  (B079.pronounOffers input (group n)).map fun (base,a) =>
    let left := if a = .Ca then pronounCode (B169.outsideBase p.person (refs n) .suffix)
                else base
    ⟨left, from79 a⟩

/-- The first member has final a, the second is ardha. The junction
occurs at a word boundary within the compound, before the suffix. -/
def compound (first : String) : String :=
  let vowel := (VowelJunction.surfaces "" .word false .a .a "").headD ""
  String.mk first.toList.dropLast ++ (if vowel = "ā" then "A" else vowel) ++ "rDa"

def place (s slp : String) (r : B080.Reading) : List Plan :=
  (B080.plans s r).filterMap fun plan => (from80 plan.affix).map (⟨slp, ·⟩)

def proposals : Source → List Plan
  | .personal p n => personal p n
  | .half => (B079.halfOffers (.simple "arDa") false .ordinary).map (⟨"arDa", from79 ·⟩)
  | .named x =>
    (B079.halfOffers (.compound x.first "arDa") (x ∈ [Named.para, .avara]) .ordinary).map
      (⟨compound x.first, from79 ·⟩)
  | .directional x d =>
    (B079.halfOffers (.compound x.first "arDa") true d).map (⟨compound x.first, from79 ·⟩)
  | .gautamaHalf => [⟨compound "gOtama", .thanj⟩]
  | .middle b => place "madhya" "maDya" (.middle b)
  | .island c h => place "dvīpa" "dvIpa" (.island c h)

-- coverage: 4.3.1 | personal_priority | Each personal pronoun has the complete series of khañ, cha and aṇ, including the dual reading.
-- coverage: 4.3.2 | personal_priority | The two nonsingular substitutions apply with both khañ and aṇ and never with cha.
-- coverage: 4.3.3 | personal_priority | Either strong suffix takes tavaka or mamaka on single reference instead of the nonsingular replacement.
-- coverage: 7.2.98 | personal_priority | Only the ordinary cha path uses the single-referent front change giving tvad or mad here.
-- connects: Panini.Batch.B079 | Panini.Batch.B169 | personal_priority | The special replacement precedes the outside-sup change, preserving the d of cha inputs alone.
theorem personal_priority (p : Owner) (n : Count) :
    let strong := match p with
      | .hearer => if n = .sg then "tavaka" else "yuzmAka"
      | .speaker => if n = .sg then "mamaka" else "asmAka"
    let base := match p with
      | .hearer => if n = .sg then "tvad" else "yuzmad"
      | .speaker => if n = .sg then "mad" else "asmad"
    personal p n = [⟨strong,.khanj⟩, ⟨base,.cha⟩, ⟨strong,.an⟩] := by
  cases p <;> cases n <;> decide

theorem referents (p : Owner) :
    possessor p .du ≠ possessor p .pl ∧ personal p .du = personal p .pl ∧
    personal p .sg ≠ personal p .du := by
  cases p <;> decide


/-! ## One realization pipeline for all the proposals -/

def marker : Suffix → B170.Marker
  | .an => .nit
  | .anj | .khanj | .vun | .thanj | .yanj => .nyit
  | _ => .plain

def affix (q : Plan) : List Char :=
  match q.suffix with
  | .khanj => B159.expandInitial ['K','a']
  | .cha => B159.expandInitial ['C','a']
  | .thanj => B173.thaSuffix q.prepared "" ['W','a']
  | .vun => B159.glideAffix true ['v','u']
  | .yat | .yanj => ['y','a']
  | .ma => ['m','a']
  | .an | .anj | .a => ['a']

def left (q : Plan) : List Char :=
  let x := B170.strengthen (.taddhita (marker q.suffix) false) q.prepared.toList
  match (affix q).head? with
  | some 'a' | some 'I' | some 'i' | some 'y' => B158.aiEdit (.tad .other) x
  | _ => x

/-- The only new dental n in this affix inventory is inside īna.
Scan over the actual preceding letters, including the suffix vowel. -/
def bodySounds (q : Plan) : List Char :=
  let l := left q
  match (affix q).dropLast with
  | ['I','n'] => l ++ ['I', B197.inPada (l ++ ['I'])]
  | rest => l ++ rest

/-- SLP1 letters used by the finite sample, converted after the sound rules. -/
def render (xs : List Char) : String := String.join (xs.map fun c => match c with
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | 'z' => "ṣ" | 'D' => "dh" | 'R' => "ṇ" | _ => String.singleton c)

def body (q : Plan) := render (bodySounds q)
def stem (q : Plan) := body q ++ "a"
def derive (x : Source) : List (Suffix × String) :=
  (proposals x).map fun q => (q.suffix, stem q)

-- coverage: 7.1.2 | personal_stems | Khañ and cha separately supply īna and īya, with the former subject to ṇatva.
-- coverage: 7.2.117 | personal_stems | Both nasal-marked strong suffixes strengthen the first vowel of the replacement.
-- coverage: 8.4.2 | personal_stems | The ṣ in the nonsingular hearer's stem acts across m, ā, k, ī in yauṣmākīṇa alone.
-- connects: Panini.Batch.B079 | Panini.Batch.B159 | personal_stems | Khañ and cha enter the same exponent expansion but have different input stems.
-- connects: Panini.Batch.B170 | Panini.Batch.B197 | personal_stems | Scan the actual strengthened stem and suffix to distinguish ṇ and n.
theorem personal_stems (p : Owner) (n : Count) :
    derive (.personal p n) = match p with
      | .hearer => if n = .sg then [(.khanj,"tāvakīna"), (.cha,"tvadīya"), (.an,"tāvaka")]
        else [(.khanj,"yauṣmākīṇa"), (.cha,"yuṣmadīya"), (.an,"yauṣmāka")]
      | .speaker => if n = .sg then [(.khanj,"māmakīna"), (.cha,"madīya"), (.an,"māmaka")]
        else [(.khanj,"āsmākīna"), (.cha,"asmadīya"), (.an,"āsmāka")] := by
  cases p <;> cases n <;> decide

-- coverage: 4.3.4 | half_stems | Bare ardha takes yat. The separate supplement supplies ṭhañ on gautamārdha.
-- coverage: 4.3.5 | half_stems | Even directional para and avara take only yat among ordinary contexts.
-- coverage: 6.1.101 | half_stems | Joining the two a sounds of the listed compound members supplies ā before the suffix stage.
-- connects: Panini.Batch.B079 | Panini.Grammar.VowelJunction | half_stems | The first-member test is made on the unjoined compound, the suffix on its merged form.
theorem half_stems :
    derive .half = [(.yat, "ardhya")] ∧
    derive (.named .para) = [(.yat,"parārdhya")] ∧
    derive (.named .avara) = [(.yat,"avarārdhya")] ∧
    derive (.named .adhama) = [(.yat,"adhamārdhya")] ∧
    derive (.named .uttama) = [(.yat,"uttamārdhya")] ∧
    derive .gautamaHalf = [(.thanj,"gautamārdhika")] := by decide

def Direction.weak : Direction → String
  | .east => "pūrvārdhya" | .south => "dakṣiṇārdhya"
def Direction.strong : Direction → String
  | .east => "paurvārdh" | .south => "dākṣiṇārdh"

-- coverage: 4.3.6 | directional_stems | East and south provide an unstrengthened yat form next to the strengthened ṭhañ form.
-- coverage: 4.3.7 | directional_stems | A village or district part replaces yat by strengthened añ, leaving ṭhañ intact.
-- coverage: 7.3.50 | directional_stems | The ṭhañ alternative supplies ika in both ordinary and geographical uses.
-- connects: Panini.Batch.B079 | Panini.Batch.B173 | directional_stems | The structurally retained ṭhañ yields the identical ika formation across the division switch.
theorem directional_stems (x : Direction) (d : Division) :
    derive (.directional x d) =
      [if d = .ordinary then (.yat, x.weak) else (.anj, x.strong ++ "a"),
       (.thanj, x.strong ++ "ika")] := by
  cases x <;> cases d <;> decide

-- coverage: 4.3.8 | middle_stems | The ordinary middle reading keeps final a of madhya before ma.
-- coverage: 4.3.9 | middle_stems | The well-proportioned reading selects a and restores the original spelling after final a loss.
-- coverage: 6.4.148 | middle_stems | Here the loss before a, as opposed to retention before ma, accounts for the seemingly unchanged derivative.
-- connects: Panini.Batch.B080 | Panini.Batch.B158 | middle_stems | Two middle senses correspond to different final edits and agree with the earlier renderer.
theorem middle_stems (b : Bool) :
    derive (.middle b) = [if b then (.a, "madhya") else (.ma, "madhyama")] ∧
    (derive (.middle b)).map Prod.snd = B080.forms "madhya" (.middle b) := by
  cases b <;> decide

-- coverage: 4.3.10 | island_stems | Coastal proximity overrides both aṇ and human vuñ with yañ.
-- connects: Panini.Batch.B080 | Panini.Batch.B159 | island_stems | The ordinary human reading alone uses the aka expansion of vuñ.
theorem island_stems (coast human : Bool) :
    derive (.island coast human) =
      [if coast then (.yanj,"dvaipya") else if human then (.vun,"dvaipaka")
        else (.an,"dvaipa")] ∧
    (derive (.island coast human)).map Prod.snd =
      B080.forms "dvīpa" (.island coast human) := by
  cases coast <;> cases human <;> decide


/-! ## Complete comparisons of the shared stems in each contrast -/

def shared (x y : Source) : List (Suffix × Suffix) :=
  (derive x).flatMap fun u =>
    ((derive y).filter fun v => decide (u.2 = v.2)).map fun v => (u.1,v.1)

private theorem stem_inj (u v : Plan) : stem u = stem v ↔ body u = body v := by
  constructor
  · intro h
    have hd := congrArg String.data h
    simp only [stem, String.data_append] at hd
    exact congrArg String.mk (List.append_cancel_right hd)
  · intro h
    simp [stem,h]

theorem shared_iff (x y : Source) (leftAffix b : Suffix) :
    (leftAffix,b) ∈ shared x y ↔ ∃ u ∈ proposals x, ∃ v ∈ proposals y,
      u.suffix = leftAffix ∧ v.suffix = b ∧ body u = body v := by
  simp only [shared, derive, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨⟨v,hv,rfl⟩,he⟩,h,h'⟩
    exact ⟨u,hu,v,hv,h,h',(stem_inj u v).mp he⟩
  · rintro ⟨u,hu,v,hv,rfl,rfl,he⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨⟨v,hv,rfl⟩,(stem_inj u v).mpr he⟩,rfl,rfl⟩

-- connects: Panini.Batch.B079 | Panini.Batch.B169 | owner_recovery | The genitive input distinguishes six owners, while each of the three derivatives retains person and only singular versus nonsingular.
theorem owner_recovery (p q : Owner) (n m : Count) :
    (possessor p n = possessor q m ↔ p = q ∧ n = m) ∧
    shared (.personal p n) (.personal q m) =
      (if p = q ∧ (n = .sg ↔ m = .sg)
       then [(.khanj,.khanj),(.cha,.cha),(.an,.an)] else []) := by
  unfold shared
  rw [personal_stems, personal_stems]
  cases p <;> cases q <;> cases n <;> cases m <;> decide

theorem direction_recovery (x y : Direction) (d e : Division) :
    shared (.directional x d) (.directional y e) =
      (if x ≠ y then [] else if d = .ordinary ∧ e = .ordinary then
        [(.yat,.yat),(.thanj,.thanj)]
       else if d ≠ .ordinary ∧ e ≠ .ordinary then [(.anj,.anj),(.thanj,.thanj)]
       else [(.thanj,.thanj)]) := by
  unfold shared
  rw [directional_stems, directional_stems]
  cases x <;> cases y <;> cases d <;> cases e <;> decide

theorem island_recovery (c h d k : Bool) :
    shared (.island c h) (.island d k) =
      (if c && d then [(.yanj,.yanj)] else if c = d ∧ h = k then
        [if h then (.vun,.vun) else (.an,.an)] else []) := by
  unfold shared
  rw [(island_stems c h).1, (island_stems d k).1]
  cases c <;> cases h <;> cases d <;> cases k <;> decide

/-! ## Recover the source together with the agreement cell -/

def forms (x : Source) (g : Paradigm.Gender) (c : Case) (n : Count) : List String :=
  (proposals x).flatMap fun q => Paradigm.forms (body q) g c n

structure Parse where
  source : Source
  plan : Plan
  row : Case
  count : Count
  deriving Repr, DecidableEq

def recover (pool : List Source) (g : Paradigm.Gender) (w : String) : List Parse :=
  pool.flatMap fun x => (proposals x).flatMap fun q =>
    (Paradigm.search (body q) g w).map fun z => ⟨x,q,z.1,z.2⟩

theorem recover_iff (pool : List Source) (g : Paradigm.Gender) (w : String)
    (x : Source) (q : Plan) (c : Case) (n : Count) :
    Parse.mk x q c n ∈ recover pool g w ↔ x ∈ pool ∧ q ∈ proposals x ∧
      w ∈ Paradigm.forms (body q) g c n := by
  simp only [recover, List.mem_flatMap, List.mem_map, Prod.exists,
    Parse.mk.injEq, Paradigm.mem_search_iff]
  constructor
  · rintro ⟨_,hx,_,hq,_,_,hw,rfl,rfl,rfl,rfl⟩
    exact ⟨hx,hq,hw⟩
  · rintro ⟨hx,hq,hw⟩
    exact ⟨x,hx,q,hq,c,n,hw,rfl,rfl,rfl,rfl⟩

theorem round_trip (pool : List Source) (g : Paradigm.Gender) (w : String)
    (x : Source) (c : Case) (n : Count) :
    (∃ q, Parse.mk x q c n ∈ recover pool g w) ↔ x ∈ pool ∧ w ∈ forms x g c n := by
  simp [recover_iff, forms, List.mem_flatMap]

/-- When two derivations meet in one stem, precisely the case and number
ambiguities of the ordinary paradigm remain. This includes both ablative
singular spellings and the neuter dual / locative singular collision. -/
-- connects: Panini.Batch.B079 | Panini.Grammar.Paradigm | joint_cells | Every pair of intersecting stem histories can share a word precisely at the readings of the first cell.
theorem joint_cells (pool : List Source) (x y : Source) (leftAffix b : Suffix)
    (h : (leftAffix,b) ∈ shared x y) (hx : x ∈ pool) (hy : y ∈ pool)
    (g : Paradigm.Gender) (c e : Case) (n m : Count) :
    ∃ u v, u.suffix = leftAffix ∧ v.suffix = b ∧ body u = body v ∧
      ((∃ w, Parse.mk x u c n ∈ recover pool g w ∧ Parse.mk y v e m ∈ recover pool g w)
        ↔ (e,m) ∈ Paradigm.readings g c n) := by
  obtain ⟨u,hu,v,hv,ha,hb,eq⟩ := (shared_iff x y leftAffix b).mp h
  refine ⟨u,v,ha,hb,eq,?_⟩
  simp only [recover_iff, hx, hy, hu, hv, true_and, eq]
  exact Paradigm.syncretism_iff (body v) g c e n m


theorem examples :
    possessor .hearer .du = "yuvayoḥ" ∧ possessor .hearer .pl = "yuṣmākam" ∧
    forms (.personal .hearer .du) .masc .nom .sg = ["yauṣmākīṇaḥ","yuṣmadīyaḥ","yauṣmākaḥ"] ∧
    forms (.personal .speaker .sg) .masc .nom .sg = ["māmakīnaḥ","madīyaḥ","māmakaḥ"] ∧
    forms (.directional .east .ordinary) .neuter .nom .sg = ["pūrvārdhyam","paurvārdhikam"] ∧
    forms (.directional .east .villagePart) .masc .nom .pl = ["paurvārdhāḥ","paurvārdhikāḥ"] ∧
    forms (.middle true) .neuter .nom .sg = ["madhyam"] ∧
    forms (.island false true) .masc .nom .sg = ["dvaipakaḥ"] := by
  decide +kernel

theorem recovery_examples :
    recover [.personal .speaker .du, .personal .speaker .pl] .masc "asmadīyaḥ" =
      [⟨.personal .speaker .du, ⟨"asmad",.cha⟩, .nom, .sg⟩,
       ⟨.personal .speaker .pl, ⟨"asmad",.cha⟩, .nom, .sg⟩] ∧
    recover [.directional .east .ordinary, .directional .east .villagePart]
      .masc "paurvārdhāḥ" =
      [⟨.directional .east .villagePart, ⟨"pUrvArDa",.anj⟩, .nom, .pl⟩] ∧
    recover [.personal .hearer .sg] .masc "yuṣmadīyaḥ" = [] ∧
    recover [.named .para] .neuter "pārārdhikam" = [] := by
  decide +kernel

/-! ## A further priority question on the singular speaker's aṇ form

The commentary on 4.1.30 restricts ṅīp even though aṇ normally receives
it by 4.1.15. The special mention of māmaka under 7.3.44 is essential.
Its k belongs to the replacement mamaka and is not affixal.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.30.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
-/

/-- Explicitly ask the ordinary 7.3.44 test about a non-affixal k. -/
def beforeK (q : Plan) : List Char :=
  let before := String.mk (bodySounds q).dropLast.dropLast
  B173.preK .variants {left := before, inSuffix := false}

def feminineAn (u : B064.Usage) (q : Plan) : List (String × B063.Stri) :=
  if q.suffix ≠ .an then [] else
    match B064.aChoice false .general u {stem := stem q, suffixName := "aṇ"} with
    | .ngip => [(body q,.ngip)]
    | .tap =>
      let vowels := if stem q = "māmaka" then ['i'] else beforeK q
      let front := (bodySounds q).dropLast.dropLast
      vowels.map fun v => (render (front ++ [v,'k']),.tap)
    | _ => []

def feminine (p : Owner) (n : Count) (u : B064.Usage) : List (String × B063.Stri) :=
  (personal p n).flatMap (feminineAn u)

-- coverage: 4.1.15 | feminine_priority | The ordinary feminine of the other personal aṇ derivatives has ṅīp in this sample.
-- coverage: 4.1.30 | feminine_priority | Māmaka has ṅīp in names and Vedic use, and ṭāp elsewhere.
-- coverage: 7.3.44 | feminine_priority | The ordinary nonaffixal k test leaves a. The māmaka supplement alone licenses i before k with ṭāp.
-- connects: Panini.Batch.B079 | Panini.Batch.B064 | feminine_priority | The actual singular speaker derivative selects the lexical exception to ordinary aṇ feminization.
-- connects: Panini.Batch.B064 | Panini.Batch.B173 | feminine_priority | The feminine choice exposes the non-affixal k and the need for the special i provision.
theorem feminine_priority (p : Owner) (n : Count) (u : B064.Usage) :
    beforeK ⟨"mamaka",.an⟩ = ['a'] ∧
    feminine p n u =
      [if p = .speaker ∧ n = .sg ∧ u = .ordinary then ("māmik", .tap)
       else (match p with
         | .hearer => if n = .sg then "tāvak" else "yauṣmāk"
         | .speaker => if n = .sg then "māmak" else "āsmāk", .ngip)] := by
  cases p <;> cases n <;> cases u <;> decide

def feminineWords (u : B064.Usage) (d : B160.Direct) (n : B160.Count) :=
  (feminine .speaker .sg u).flatMap fun x => Feminine.inflect x.1 x.2 d n

-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | speaker_readings | Ordinary māmikā and māmakī as a name use different direct paradigms, with the same ī template for Vedic stem selection.
theorem speaker_readings (u : B064.Usage) (d : B160.Direct) (n : B160.Count) :
    feminineWords u d n = [if u = .ordinary then "māmik" ++ Feminine.tail .tap d n
      else "māmak" ++ Feminine.tail .ngip d n] := by
  simp only [feminineWords, (feminine_priority .speaker .sg u).2]
  cases u <;> simp [Feminine.inflect_eq]


/-- In these direct paradigms the distinction between ordinary and
restricted usage survives every number and case. Case ambiguity in the
plural is confined to the ordinary route. -/
theorem speaker_cells (u v : B064.Usage) (d e : B160.Direct) (n k : B160.Count) :
    (∃ w ∈ feminineWords u d n, w ∈ feminineWords v e k) ↔
      (u = .ordinary ↔ v = .ordinary) ∧ n = k ∧
      (d = e ∨ n = .du ∨ (u = .ordinary ∧ n = .pl)) := by
  simp only [speaker_readings, List.mem_singleton, exists_eq_left]
  by_cases hu : u = .ordinary <;> by_cases hv : v = .ordinary <;>
    simp [hu,hv,Feminine.cells_eq_iff] <;>
    cases d <;> cases e <;> cases n <;> cases k <;> decide

theorem feminine_examples :
    feminineWords .ordinary .nom .sg = ["māmikā"] ∧
    feminineWords .name .nom .sg = ["māmakī"] ∧
    feminineWords .vedic .acc .sg = ["māmakīm"] ∧
    feminineWords .ordinary .acc .pl = ["māmikāḥ"] ∧
    feminineWords .name .acc .pl = ["māmakīḥ"] := by
  simp only [speaker_readings]
  decide

end Panini.Derivation.PersonalPlaces
