import Panini.Batch.B007
import Panini.Batch.B087
import Panini.Batch.B088
import Panini.Batch.B095
import Panini.Batch.B151
import Panini.Batch.B163
import Panini.Derivation.DeityChoices
import Panini.Derivation.Feminine
import Panini.Elision

/-!
# Products, parts and the fruit of a tree, 4.3.157–168

Assume the supplied genitive paraphrase in the material or part
sense. In particular *māna* in 4.3.162 is a particular product.
In 4.3.163–167 the fruit can be viewed as a product or a part.
We consider the nine trees of B087, ordinary speech, no accent.
We keep *luk* and *lup* distinct through stem formation and inflection.
The final pair in 4.3.168 deletes an earlier nominal suffix while
selecting a fresh one. We assume an eligible base of 5.1.1–2 in
the inner derivation. Flower, root, grain and further gaṇa extensions
are outside this fragment.

Kāśikā ad 4.3.154–168 for the contrasts and examples, including
jāmbavāni, jambūni and harītakyaḥ. Follow B087 for the two fallback
affixes of the fibers and for the source-number convention on jambū.
The Nyāsa and Kāśikā make gender-only inheritance explicit for harītakī.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.167.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.168.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
-/

namespace Panini.Derivation.PlantProducts

open Batch Grammar
open B087 (Base Target Affix Tree Operation Number)
open DeityChoices (encode iast)

/-! ### A shared material boundary

The first vowel is read as one token, consonants in the bases as
IAST. The lexical y boundary of nyagrodha is supplied for the
naiyagrodha example. The bhāva of the base and the final marker
are available separately from the exponent. We invoke the bha
edits before a vowel or y, so that *dru* differs before *vaya*.
-/

def marked : Affix → B170.Marker
  | .«aṇ» => .nit | .«ṭhak» => .kit
  | a => if a.«ñit» then .nyit else .plain

def exponent : Affix → List Char
  | .«vuñ» => B159.glideAffix true ['v','u']
  | .«ḍhañ» => B159.expandInitial ['Q','a']
  | a => a.body.data

def vanta (beforeY : Bool) : List Char :=
  let xs := if beforeY then B126.beforeY ⟨.internal,.nominal,some 0⟩ (.p .o)
    else B126.beforeVowel (.p .o)
  xs.map fun
    | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F' | .p x => B175.code x

def attach (w : String) (m : B170.Marker) (z : List Char) : String :=
  let b := B170.strengthen (.taddhita m (w == "nyagrodha")) (encode w.data)
  let y := z.head? == some 'y'
  if y || z.head?.any B170.vocalic then
    let u := B158.uEdit (.tad .other) b
    let body := if u.getLast? = some 'o' then u.dropLast ++ vanta y
                else B158.aiEdit (.tad .other) u
    iast (body ++ z)
  else iast (b ++ z)

def spell (w : String) (a : Affix) := attach w (marked a) (exponent a)

def lemma : Base → String
  | .animal .kapota => "kapota" | .animal .«mayūra» => "mayūra"
  | .animal .tittiri => "tittiri" | .animal .«uṣṭra» => "uṣṭra"
  | .animal .«eṇa» => "eṇa" | .animal .«eṇī» => "eṇī"
  | .animal .go => "go" | .metal .rajata => "rajata"
  | .metal .«sīsa» => "sīsa" | .metal .loha => "loha"
  | .«umā» => "umā" | .«ūrṇā» => "ūrṇā"
  | .payas => "payas" | .dru => "dru"

def products (b : Base) (t : Target) :=
  (B087.choices b t).map fun a => (a,spell (lemma b) a)

-- coverage: 4.3.157 | products_exact | The animal exception uṣṭra uses graded aka instead of the ordinary animal exponent.
-- coverage: 4.3.158 | products_exact | Both fiber words realize vuñ and their independent graded fallback branches.
-- coverage: 4.3.159 | products_exact | The eya expansion distinguishes the doe derivative from the male animal with añ.
-- coverage: 4.3.160 | products_exact | Cow and milk retain the yat branch across all four product and part targets.
-- connects: Panini.Batch.B087 | Panini.Batch.B159 | products_exact | Expanding vu and ḍh after technical affix selection reproduces every corresponding lexical grade example.
-- connects: Panini.Batch.B087 | Panini.Batch.B170 | products_exact | Independent initial strengthening and boundary computation agree with the supplied stem table on all fourteen bases.
theorem products_exact (b : Base) (t : Target) :
    (products b t).map Prod.snd = B087.stems b t := by
  cases b with
  | animal a => cases a <;> cases t <;> decide
  | metal m => cases m <;> cases t <;> decide
  | _ => cases t <;> decide

-- coverage: 4.3.161 | measure_iff | Wood gives dravya on every non-measure target.
-- coverage: 4.3.162 | measure_iff | Vaya blocks both yat and final u grading exactly on the wood-measure branch.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | measure_iff | The u to o and o to av steps combine before yat while cow already has o.
theorem measure_iff (t : Target) :
    (products .dru t = [(.vaya,"druvaya")] ↔ t = .measure) ∧
    (products .dru t = [(.yat,"dravya")] ↔ t ≠ .measure) ∧
    products (.animal .go) t = [(.yat,"gavya")] ∧
    products .payas t = [(.yat,"payasya")] := by
  cases t <;> decide

/-- Feed an actual product or part back into the 4.3.155 sample.
We assume the ordinary mayaṭ context of B087 when no ñit intervenes. -/
def further (t : Target) (p : Affix × String) :=
  let s := if t = .part then B087.Sense.avayava else .«vikāra»
  let a := B087.nextSuffix s p.1
  (a,spell p.2 a)

-- coverage: 4.3.155 | persistence | Every actual ñit result in the sample takes añ and survives unchanged in spelling on the next step.
theorem persistence (b : Base) (t : Target) (p : Affix × String)
    (hp : p ∈ products b t) (hn : p.1.«ñit» = true) :
    further t p = (Affix.«añ»,p.2) := by
  suffices (products b t).all (fun z => !z.1.«ñit» || further t z == (Affix.«añ»,z.2)) by
    simpa [hn] using List.all_eq_true.mp this p hp
  cases b with
  | animal a => cases a <;> cases t <;> decide
  | metal m => cases m <;> cases t <;> decide
  | _ => cases t <;> decide

theorem fiber_contrast (t : Target) :
    (products .«umā» t).map (further t) = [(.«añ»,"aumaka"),(.«mayaṭ»,"aumamaya")] ∧
    (products .«ūrṇā» t).map (further t) = [(.«añ»,"aurṇaka"),(.«añ»,"aurṇa")] ∧
    (products (.animal .«uṣṭra») t).map (further t) = [(.«añ»,"auṣṭraka")] ∧
    (products (.animal .«eṇī») t).map (further t) = [(.«añ»,"aiṇeya")] := by
  cases t <;> decide

/-! ### A silent suffix and what it controls

The input affix is a parameter of the fruit planner, even where this
model does not identify it. All actual fruit operations turn out to be
independent of it. Only on jambū do we analyze the incoming añ itself.
This avoids guessing which nominal suffix was lost on the remaining
trees. The source retains its lexical gender.
-/

def tree : Tree → String
  | .«āmalakī» => "āmalakī" | .«badarī» => "badarī"
  | .«plakṣa» => "plakṣa" | .nyagrodha => "nyagrodha" | .«aśvattha» => "aśvattha"
  | .«jambū» => "jambū" | .«harītakī» => "harītakī"
  | .«kośātakī» => "kośātakī" | .«nakharajanī» => "nakharajanī"

def steps (t : Tree) := B087.fruitOps t true .«añ»

theorem insensitive (t : Tree) (a : Affix) :
    B087.fruitOps t true a = steps t ∧ B087.fruitOps t false a = [.keep a] := by
  cases t <;> exact ⟨rfl,rfl⟩

def number : Number → B007.Number
  | .sg => .singular | .du => .dual | .pl => .plural

def sourceGender : Tree → B007.Gender
  | .«plakṣa» | .nyagrodha | .«aśvattha» => .masculine
  | _ => .feminine

def group : Tree → B007.LupGroup
  | .«harītakī» | .«kośātakī» | .«nakharajanī» => .haritaki
  | _ => .regular

def loss : Operation → B007.Loss
  | .luk => .taddhitaLuk | .lup => .taddhitaLup | .keep _ => .none

def features (t : Tree) (source fruit : Number) (o : Operation) :=
  B007.agree (loss o) ⟨sourceGender t,number source⟩ ⟨.neuter,number fruit⟩ (group t)

def convert (r : B087.Reading) : B007.Features :=
  ⟨if r.gender = .feminine then .feminine else .neuter,number r.number⟩

-- coverage: 1.2.51 | agreement | Full transfer for jambū lup and gender alone for harītakyādi give the specified features for every licensed branch.
-- connects: Panini.Batch.B007 | Panini.Batch.B087 | agreement | Independent computation of gender and number agrees with the fruit planner even where the two numbers differ.
theorem agreement (t : Tree) (source fruit : Number) (o : Operation) (h : o ∈ steps t) :
    features t source fruit o = convert (B087.readFruit t source fruit o) := by
  cases t <;> cases o <;> first | rfl | simp [steps,B087.fruitOps] at h

/-- For the three reachable jambū operations the exponent after
marker removal is a, whether from aṇ or añ. -/
def jambuSlot : Operation → Elision.Slot Affix
  | .keep a => .overt ⟨a,⟨.a,[]⟩⟩
  | .luk => .elided (.named .luk) ⟨.«añ»,⟨.a,[]⟩⟩
  | .lup => .elided (.named .lup) ⟨.«añ»,⟨.a,[]⟩⟩

-- coverage: 4.3.165 | jambu_history | Only overt aṇ can trigger grading on jambū fruit, the two zero paths retain the history of añ.
-- connects: Panini.Elision | Panini.Batch.B087 | jambu_history | The trace distinguishes history from the narrower suffix conditions available for aṅga operations.
theorem jambu_history :
    (steps .«jambū»).map (fun o => (jambuSlot o).condition .other) =
      [some .«aṇ»,some .«añ»,some .«añ»] ∧
    (steps .«jambū»).map (fun o => (jambuSlot o).condition .anga) =
      [some .«aṇ»,none,none] ∧
    (steps .«jambū»).map (fun o => (jambuSlot o).surface) = [[.a],[],[]] ∧
    (steps .«jambū»).map (fun o => (jambuSlot o).lumat) = [none,some .luk,some .lup] := by
  decide

def fruitStem (t : Tree) (o : Operation) : String :=
  let g := (features t .sg .sg o).gender
  let b := (tree t).dropRight 1
  if t = .«jambū» then
    match (jambuSlot o).condition .anga with
    | some a => spell (tree t) a
    | none => B007.realize (.taddhita .simple) g false (loss o) "" (.bare b .longU)
  else match o with
    | .keep a => spell (tree t) a
    | .luk | .lup => B007.realize (.taddhita .simple) g (o == .luk) (loss o) "" (.femI b)

-- coverage: 4.3.163 | lost_feminine | Both ordinary fruit names lose their feminine extension in luk and have an ungraded a-stem.
-- coverage: 1.2.49 | lost_feminine | The same luk that removes the product suffix restores final a of āmalakī and badarī.
-- connects: Panini.Batch.B087 | Panini.Batch.B007 | lost_feminine | Fruit luk feeds the earlier feminine-loss rule on real outputs.
theorem lost_feminine :
    (steps .«āmalakī»).map (fruitStem .«āmalakī») = ["āmalaka"] ∧
    (steps .«badarī»).map (fruitStem .«badarī») = ["badara"] ∧
    (steps .«harītakī»).map (fruitStem .«harītakī») = ["harītakī"] := by decide

-- coverage: 4.3.164 | overt_fruit | Three plakṣādi bases display graded aṇ even where the ordinary outcome would have no suffix.
-- connects: Panini.Batch.B087 | Panini.Batch.B170 | overt_fruit | Apply the y boundary branch to nyagrodha and ordinary initial grading to two other tree names.
theorem overt_fruit :
    (steps .«plakṣa»).map (fruitStem .«plakṣa») = ["plākṣa"] ∧
    (steps .nyagrodha).map (fruitStem .nyagrodha) = ["naiyagrodha"] ∧
    (steps .«aśvattha»).map (fruitStem .«aśvattha») = ["āśvattha"] ∧
    (steps .«jambū»).map (fruitStem .«jambū») = ["jāmbava","jambu","jambū"] := by decide

/-! ### Nominatives at pause

The spelling for *jambu* uses the neuter short-u analysis. Feed the
ordinary ik stem into the nasal augment and then apply lengthening
before śi. For feminine *jambū* it is the retained s of su which
distinguishes the singular from a feminine in ṅī. All three numbers
are calculated for this ordinary ū paradigm. The use of non-singular
source trees for *lup* is the prediction of B087's regular agreement
analysis. The cited singular example alone is explicit in the Kāśikā.
-/

def count : B007.Number → B160.Count
  | .singular => .sg | .dual => .du | .plural => .pl

def uTail (n : B160.Count) (e : B160.Ending) : List String :=
  let old : B163.Ending := match n with | .sg => .su | .du => .au | .pl => .jas
  (B163.neuterBase [.listed .u] old).flatMap fun f =>
    let b := (f.body.map fun x => B175.code x.base).reverse
    match e with
    | .luk => [iast b.reverse]
    | .replace "śī" => [iast b.reverse ++ "ī"]
    | .replace "śi" =>
      (B151.nominal .ordinary .shi .lexical b).map fun t => iast t.reverse ++ "i"
    | _ => []

def neuter (w : String) (n : B160.Count) : List String :=
  let e := B160.directEnding ⟨w.data,.common,true⟩ .nom n
  let z := if w.data.getLast? = some 'u' then uTail n e else Paradigm.neuterDirect e
  let b := w.dropRight 1
  z.map fun tail => b ++ Paradigm.nasal (Integration.Retroflex.nasalAfter b == 'R') tail

def withS (w : String) : List String :=
  if Visarga.atSite w true Visarga.nominal .pause = [.visarga] then [w ++ "ḥ"] else []

def longU (b : String) (n : B160.Count) : List String :=
  let old := match n with
    | .sg => B128.Sup.su | .du => .au | .pl => .jas
  (B128.nominal .u .long old .fem .ordinary).flatMap fun z =>
    match z with
    | ['U','s'] =>
      if B126.endingResidue .uu .neither .su [.p .s] = [.p .s] then withS (b ++ "ū")
      else []
    | ['U','O'] => VowelJunction.surfaces b .internal false .uu .au ""
    | ['U','a','s'] => (VowelJunction.surfaces b .internal false .uu .a "").flatMap withS
    | _ => []

def inflect (t : Tree) (o : Operation) (n : B160.Count) : List String :=
  let w := fruitStem t o
  if (features t .sg .sg o).gender = .neuter then neuter w n
  else if w.data.getLast? = some 'ū' then longU (w.dropRight 1) n
  else Feminine.inflect (w.dropRight 1) .ngip .nom n

structure Request where
  name : Tree
  source : Number
  fruit : Number
  deriving DecidableEq, Repr

def observed (q : Request) (o : Operation) :=
  count (features q.name q.source q.fruit o).number

def Request.forms (q : Request) (o : Operation) :=
  inflect q.name o (observed q o)

def generate (q : Request) : List (Operation × String) :=
  (steps q.name).flatMap fun o => (q.forms o).map (o,·)

theorem generate_iff (q : Request) (o : Operation) (w : String) :
    (o,w) ∈ generate q ↔ o ∈ steps q.name ∧ w ∈ q.forms o := by
  simp only [generate,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ho,_,hw,rfl,rfl⟩
    exact ⟨ho,hw⟩
  · rintro ⟨ho,hw⟩
    exact ⟨o,ho,w,hw,rfl,rfl⟩

-- coverage: 4.3.166 | jambu | Three singular fruit words include distinct neuter and feminine outcomes for the two elisions.
-- connects: Panini.Batch.B087 | Panini.Batch.B160 | jambu | The neuter jambū paths reach different singular endings, am and luk.
-- connects: Panini.Batch.B163 | Panini.Batch.B151 | jambu | Num gives un before both śī and śi, with lengthening only for the latter.
theorem jambu :
    generate ⟨.«jambū»,.sg,.sg⟩ =
      [(.keep .«aṇ»,"jāmbavam"),(.luk,"jambu"),(.lup,"jambūḥ")] ∧
    generate ⟨.«jambū»,.sg,.du⟩ =
      [(.keep .«aṇ»,"jāmbave"),(.luk,"jambunī"),(.lup,"jambūḥ")] ∧
    generate ⟨.«jambū»,.sg,.pl⟩ =
      [(.keep .«aṇ»,"jāmbavāni"),(.luk,"jambūni"),(.lup,"jambūḥ")] := by decide +kernel

-- coverage: 4.3.167 | haritaki | A single tree as well as multiple trees can give the feminine dual and plural of the fruit.
-- connects: Panini.Batch.B007 | Panini.Derivation.Feminine | haritaki | Transfer gender alone before computing feminine ī inflection.
theorem haritaki (s : Number) :
    generate ⟨.«harītakī»,s,.sg⟩ = [(.lup,"harītakī")] ∧
    generate ⟨.«harītakī»,s,.du⟩ = [(.lup,"harītakyau")] ∧
    generate ⟨.«harītakī»,s,.pl⟩ = [(.lup,"harītakyaḥ")] := by
  cases s <;> decide +kernel

/-- The target number usually survives. The regular lup copies the
tree number instead. -/
theorem observed_eq (q : Request) (o : Operation) (h : o ∈ steps q.name) :
    observed q o = if q.name = .«jambū» ∧ o = .lup then count (number q.source)
                   else count (number q.fruit) := by
  obtain ⟨t,s,f⟩ := q
  cases t <;> cases o <;> first | rfl | simp [steps,B087.fruitOps] at h

/-! ### A complete inverse for these fruit nouns

There are 11 branches, each with 3 distinct surface numbers. Every
word determines its tree species, operation and *observed* number.
A word therefore leaves three possible ordered pairs of source and
target numbers. Which coordinate is free depends on the operation.
-/

structure Key where
  tree : Tree
  op : Operation
  n : B160.Count
  deriving DecidableEq, Repr

def key (q : Request) (o : Operation) : Key := ⟨q.name,o,observed q o⟩

def trees : List Tree :=
  [.«āmalakī»,.«badarī»,.«plakṣa»,.nyagrodha,.«aśvattha»,.«jambū»,
   .«harītakī»,.«kośātakī»,.«nakharajanī»]

def keys := trees.flatMap fun t =>
  (steps t).flatMap fun o => [B160.Count.sg,.du,.pl].map fun n => Key.mk t o n

theorem keys_iff (k : Key) : k ∈ keys ↔ k.op ∈ steps k.tree := by
  obtain ⟨t,o,n⟩ := k
  have ht : t ∈ trees := by cases t <;> decide
  simp only [keys,List.mem_flatMap,List.mem_map,Key.mk.injEq]
  constructor
  · rintro ⟨_,_,_,ho,_,_,rfl,rfl,rfl⟩
    exact ho
  · intro ho
    exact ⟨t,ht,o,ho,n,by cases n <;> decide,rfl,rfl,rfl⟩

def row (t : Tree) (o : Operation) (s d p : String) : List (Key × String) :=
  [(⟨t,o,.sg⟩,s),(⟨t,o,.du⟩,d),(⟨t,o,.pl⟩,p)]

def lexicon :=
  row .«āmalakī» .luk "āmalakam" "āmalake" "āmalakāni" ++
  row .«badarī» .luk "badaram" "badare" "badarāṇi" ++
  row .«plakṣa» (.keep .«aṇ») "plākṣam" "plākṣe" "plākṣāṇi" ++
  row .nyagrodha (.keep .«aṇ») "naiyagrodham" "naiyagrodhe" "naiyagrodhāni" ++
  row .«aśvattha» (.keep .«aṇ») "āśvattham" "āśvatthe" "āśvatthāni" ++
  row .«jambū» (.keep .«aṇ») "jāmbavam" "jāmbave" "jāmbavāni" ++
  row .«jambū» .luk "jambu" "jambunī" "jambūni" ++
  row .«jambū» .lup "jambūḥ" "jambvau" "jambvaḥ" ++
  row .«harītakī» .lup "harītakī" "harītakyau" "harītakyaḥ" ++
  row .«kośātakī» .lup "kośātakī" "kośātakyau" "kośātakyaḥ" ++
  row .«nakharajanī» .lup "nakharajanī" "nakharajanyau" "nakharajanyaḥ"

theorem keys_exact : lexicon.map Prod.fst = keys ∧ keys.length = 33 ∧
    (lexicon.map Prod.snd).Nodup := by decide +kernel

-- connects: Panini.Integration.Retroflex | Panini.Batch.B087 | exact_word | Every licensed nominative computed independently, including retroflex plural endings in badarāṇi and plākṣāṇi.
theorem exact_word (k : Key) (w : String) (h : (k,w) ∈ lexicon) :
    inflect k.tree k.op k.n = [w] := by
  have eq : lexicon.map (fun e => inflect e.1.tree e.1.op e.1.n) =
      lexicon.map (fun e => [e.2]) := by decide +kernel
  exact List.map_eq_map_iff.mp eq (k,w) h

def parse (w : String) := (lexicon.filter (fun e => e.2 == w)).map Prod.fst

theorem parse_word (k : Key) (w : String) (h : (k,w) ∈ lexicon) :
    parse w = [k] := by
  have eq : lexicon.map (fun e => parse e.2) = lexicon.map (fun e => [e.1]) := by
    decide +kernel
  exact List.map_eq_map_iff.mp eq (k,w) h

theorem parse_exact (q : Request) (o : Operation) (w : String) :
    (o,w) ∈ generate q ↔ parse w = [key q o] := by
  rw [generate_iff]
  constructor
  · rintro ⟨ho,hw⟩
    have h : key q o ∈ lexicon.map Prod.fst := by
      rw [keys_exact.1,keys_iff]
      exact ho
    obtain ⟨⟨k,v⟩,hk,e⟩ := List.mem_map.mp h
    change k = key q o at e
    subst k
    have eq : q.forms o = [v] := exact_word _ _ hk
    rw [eq,List.mem_singleton] at hw
    exact hw.symm ▸ parse_word _ _ hk
  · intro hp
    have h : key q o ∈ parse w := by rw [hp]; simp
    obtain ⟨⟨k,v⟩,hf,e⟩ := List.mem_map.mp h
    change k = key q o at e
    subst k
    obtain ⟨hk,he⟩ := List.mem_filter.mp hf
    change (v == w) = true at he
    rw [beq_iff_eq] at he
    subst v
    have hm : key q o ∈ lexicon.map Prod.fst := List.mem_map.mpr ⟨(_,w),hk,rfl⟩
    rw [keys_exact.1,keys_iff] at hm
    have eq : q.forms o = [w] := exact_word _ _ hk
    exact ⟨hm,by rw [eq]; simp⟩

def fromCount : B160.Count → Number
  | .sg => .sg | .du => .du | .pl => .pl

def restore (k : Key) (free : Number) : Request :=
  if k.tree = .«jambū» ∧ k.op = .lup then ⟨k.tree,fromCount k.n,free⟩
  else ⟨k.tree,free,fromCount k.n⟩

def hidden (q : Request) (o : Operation) :=
  if q.name = .«jambū» ∧ o = .lup then q.fruit else q.source

theorem restore_key (k : Key) (h : k.op ∈ steps k.tree) (f : Number) :
    key (restore k f) k.op = k ∧ hidden (restore k f) k.op = f := by
  obtain ⟨t,o,n⟩ := k
  change o ∈ steps t at h
  have hc : count (number (fromCount n)) = n := by cases n <;> rfl
  by_cases hj : t = .«jambū» ∧ o = .lup
  · simp only [restore,key,hidden,observed_eq ⟨t,fromCount n,f⟩ o h,if_pos hj,hc]
    simp
  · simp [restore,key,hidden,observed_eq ⟨t,f,fromCount n⟩ o h,hj,hc]

theorem key_restore (q : Request) (o : Operation) (h : o ∈ steps q.name) :
    restore (key q o) (hidden q o) = q := by
  have hc (n : Number) : fromCount (count (number n)) = n := by cases n <;> rfl
  by_cases hj : q.name = .«jambū» ∧ o = .lup
  · simp only [restore,key,hidden,observed_eq q o h,if_pos hj,hc]
  · simp [restore,key,hidden,observed_eq q o h,hj,hc]

def alternatives (k : Key) :=
  [Number.sg,.du,.pl].map fun f => (restore k f,k.op)

def recover (w : String) := (parse w).flatMap alternatives

theorem recovery (q : Request) (o : Operation) (w : String) :
    (q,o) ∈ recover w ↔ (o,w) ∈ generate q := by
  constructor
  · intro hm
    obtain ⟨k,hk,hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨k',v⟩,hf,e⟩ := List.mem_map.mp hk
    change k' = k at e
    subst k'
    obtain ⟨he,hv⟩ := List.mem_filter.mp hf
    change (v == w) = true at hv
    rw [beq_iff_eq] at hv
    subst v
    have hh : k ∈ lexicon.map Prod.fst := List.mem_map.mpr ⟨(_,w),he,rfl⟩
    rw [keys_exact.1,keys_iff] at hh
    obtain ⟨f,_,e⟩ := List.mem_map.mp hmem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [parse_exact,(restore_key k hh f).1]
    exact parse_word _ _ he
  · intro h
    rw [recover,(parse_exact _ _ _).mp h,List.flatMap_singleton]
    exact List.mem_map.mpr ⟨hidden q o,by cases hidden q o <;> decide,
      Prod.ext (key_restore q o ((generate_iff _ _ _).mp h).1) rfl⟩

theorem exactly_three (q : Request) (o : Operation) (w : String) (h : (o,w) ∈ generate q) :
    (recover w).length = 3 ∧ (recover w).Nodup := by
  have hh : (key q o).op ∈ steps (key q o).tree := ((generate_iff _ _ _).mp h).1
  rw [recover,(parse_exact _ _ _).mp h,List.flatMap_singleton]
  refine ⟨rfl,?_⟩
  have inj (a b : Number) (e : restore (key q o) a = restore (key q o) b) : a = b := by
    rw [← (restore_key _ hh a).2,e,(restore_key _ hh b).2]
  simp [alternatives]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e
    cases inj .sg .du e
  · intro e
    cases inj .sg .pl e
  · intro e
    cases inj .du .pl e

/-- The hidden coordinate is the source for harītakī. On the regular
lup reading of jambū it is the number of fruits. -/
theorem hidden_numbers :
    recover "harītakyaḥ" =
      [(⟨.«harītakī»,.sg,.pl⟩,.lup),(⟨.«harītakī»,.du,.pl⟩,.lup),
       (⟨.«harītakī»,.pl,.pl⟩,.lup)] ∧
    recover "jambūḥ" =
      [(⟨.«jambū»,.sg,.sg⟩,.lup),(⟨.«jambū»,.sg,.du⟩,.lup),(⟨.«jambū»,.sg,.pl⟩,.lup)] ∧
    recover "badarāni" = [] ∧ recover "jambūnam" = [] := by decide +kernel

/-! ### Suppressing an inner layer

For 4.3.168 we start with the bases of 5.1.1–2, in the *hita*
sample. We keep their complete spelling and affix in the history,
even though the next product is formed on the base without that
suffix. All forms in this last section are uninflected stems.
The independent feminine and neuter fruit cases above concern loss
of the fruit affix itself.
-/

inductive Material where
  | kamsa | parasu
  deriving DecidableEq, Repr

def Material.iast : Material → String
  | .kamsa => "kaṃsa"
  | .parasu => "paraśu"

def Material.slp : Material → String
  | .kamsa => "kaMsa"
  | .parasu => "paraSu"

def innerAffix : B095.Affix → Option B088.Affix
  | .cha => some .Ca | .yat => some .yat
  | _ => none

def spellLayer (w : String) : B088.Affix → Option String
  | .Ca => some (attach w .plain (B159.expandInitial ['C','a']))
  | .yat => some (spell w .yat)
  | .yaY => some (attach w .nyit ['y','a'])
  | .aY => some (spell w .«añ»)
  | _ => none

structure Replacement where
  old : B088.Affix
  priorStem : String
  new : B088.Affix
  stem : String
  deriving DecidableEq, Repr

def replaceLayer (m : Material) (r : B087.Sense) (a : B088.Affix) : Option Replacement := do
  if r ≠ .«vikāra» then return ← none
  let w ← spellLayer m.iast a
  let result ← B088.vikara ⟨(m,a,w),m.slp,a⟩
  let (origin,old,prior) := result.history
  let stem ← spellLayer origin.iast result.outer
  return ⟨old,prior,result.outer,stem⟩

def layers (m : Material) (r : B087.Sense) :=
  (B095.preKrita m.iast false none).filterMap fun a =>
    (innerAffix a).bind (replaceLayer m r)

def trace : Material → Replacement
  | .kamsa => ⟨.Ca,"kaṃsīya",.yaY,"kāṃsya"⟩
  | .parasu => ⟨.yat,"paraśavya",.aY,"pāraśava"⟩

-- coverage: 4.3.168 | replacement | The two vikāra readings suppress their own inner affixes and give kāṃsya and pāraśava in the prescribed pairing.
-- coverage: 5.1.1 | replacement | The inner hitam reading of kaṃsa gets cha becoming īya before material transformation.
-- coverage: 5.1.2 | replacement | The inner hitam reading of paraśu gets yat, realized with av before y.
-- connects: Panini.Batch.B095 | Panini.Batch.B088 | replacement | Actual pre-krīta output licenses both ordered replacements with the inner spelling in the preserved history.
-- connects: Panini.Batch.B088 | Panini.Batch.B170 | replacement | Grading after inner deletion recovers both words, while grading the full previous stem fails on each.
theorem replacement (m : Material) (r : B087.Sense) :
    layers m r = (if r = .«vikāra» then [trace m] else []) ∧
    spellLayer (trace m).priorStem (trace m).new ≠ some (trace m).stem ∧
    spell (trace m).stem .«añ» = (trace m).stem := by
  cases m <;> cases r <;> decide +kernel

theorem eligible (m : Material) (r : B087.Sense) (a : B088.Affix) :
    (replaceLayer m r a).isSome = true ↔ r = .«vikāra» ∧ a = (trace m).old := by
  cases m <;> cases r <;> cases a <;> decide

end Panini.Derivation.PlantProducts
