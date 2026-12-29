import Panini.RuleExact

/-!
# The Vedic formations of 3.1.123 and 3.1.42

We follow the pinned padaccheda and the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/),
including the restriction to gold in its comment on the final
compound. [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.123.htm) explains the two derivations of
devahūya and the count of suffixes in the summary verses.
[Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः)
takes the final word as a karmadhāraya and the gold condition as
concerning what it denotes. For devayajyā I read ya with the
Puṣpā text, the verse and Nyāsa. The running Kāśikā on the
Sanskrit Documents page has a different reading, yat.

The operation fixes the marked affix and the actual lexical stem.
The outputs are before case endings and general accent rules.
The two explicitly feminine citations already include their long ā.
Other citations give the common stem, even where a commentary
illustration is feminine, as for khanyā. Independent questions of
assigning a kṛtya to a kāraka are outside this lexical prescription.

The source is the internal derivation of the cited word. A surrounding
compound lies outside it. The left list identifies actual preverbs and
companion words in the construction, not substrings of the verb.
The root keys denote the individual entries of the commentary. These
include kṛt of cutting, hveñ of calling, hu of offering, śiṣ of
leaving a remainder, mṛṅ of dying, stṛñ of covering, dhvṛ (hūrcchane),
and ci of gathering. There is no generic fallback to homonyms.
-/
namespace Panini.Certified.VedicGerundives

inductive Root where
  | krt | hve | hu | ni | shis | mr | str | dhvr | khan | yaj
  | prach | siv | vad | bhu | stu | ci
  | other (name : String)
  deriving DecidableEq

inductive Prior where
  | preverb (key : String)
  | nominal (key : String)
  deriving DecidableEq

inductive Following where
  | karmadharaya (key : String)
  | other (key : String)
  deriving DecidableEq

structure Source where
  root : Root
  left : List Prior := []
  right : Option Following := none
  gold : Bool := false
  feminine : Bool := false
  vedic : Bool := true

structure Result where
  suffix : String
  stem : String
  deriving DecidableEq

structure Query where
  input : Source
  result : Result

/-- The two summary verses count from one. In particular the bare
ya at position eleven differs from both yat and ṇyat. -/
def marked (n : Nat) :=
  if n == 11 then "ya"
  else if 6 ≤ n ∧ n ≤ 9 then "yat"
  else if (2 ≤ n ∧ n ≤ 5) ∨ n = 12 ∨ n = 13 then "kyap"
  else "ṇyat"

def item (b : Bool) (n : Nat) (a z : String) : List Result :=
  if b then [⟨marked n,a ++ z⟩] else []

theorem item_iff (b : Bool) (n : Nat) (a z : String) (r : Result) :
    r ∈ item b n a z ↔ b = true ∧ r = ⟨marked n,a ++ z⟩ := by
  cases b <;> simp [item]

def build (s : Source) : List Result :=
  let pre := fun w => s.left == [Prior.preverb w]
  let word := fun w => s.left == [Prior.nominal w]
  let bare := s.left.isEmpty
  match s.root with
  | .krt => item (pre "nis") 1 "niṣ" "ṭarkya"
  | .hve | .hu => item (word "deva") 2 "deva" "hūya"
  | .ni => item (pre "pra") 3 "pra" "ṇīya" ++ item (pre "ud") 4 "un" "nīya"
  | .shis => item (pre "ud") 5 "uc" "chiṣya"
  | .mr => item bare 6 "mar" "ya"
  | .str => item (bare && s.feminine) 7 "star" "yā"
  | .dhvr => item bare 8 "dhvar" "ya"
  | .khan => item bare 9 "khan" "ya" ++ item bare 10 "khān" "ya"
  | .yaj => item (word "deva" && s.feminine) 11 "deva" "yajyā"
  | .prach => item (pre "ā") 12 "ā" "pṛcchya"
  | .siv => item (pre "prati") 13 "prati" "ṣīvya"
  | .vad => item (word "brahman") 14 "brahma" "vādya"
  | .bhu => item bare 15 "bhāv" "ya"
  | .stu => item bare 16 "stāv" "ya"
  | .ci => item (pre "upa" && s.gold) 17 "upacāyya" "pṛḍa"
  | .other _ => []

def resolve (q : Query) :=
  let s := q.input
  let right := if s.root == .ci then some (Following.karmadharaya "pṛḍa") else none
  s.vedic && s.right == right && (build s).contains q.result

/-! The reference groups the readings by grammatical suffix and gives
the citation strings independently of the numbering and boundary
spellings in the generator. -/

def Nyat (s : Source) (w : String) :=
  (s.root = .krt ∧ s.left = [.preverb "nis"] ∧ w = "niṣṭarkya") ∨
  (s.root = .khan ∧ s.left = [] ∧ w = "khānya") ∨
  (s.root = .vad ∧ s.left = [.nominal "brahman"] ∧ w = "brahmavādya") ∨
  (s.root = .bhu ∧ s.left = [] ∧ w = "bhāvya") ∨
  (s.root = .stu ∧ s.left = [] ∧ w = "stāvya")

def Kyap (s : Source) (w : String) :=
  ((s.root = .hve ∨ s.root = .hu) ∧ s.left = [.nominal "deva"] ∧ w = "devahūya") ∨
  (s.root = .ni ∧ s.left = [.preverb "pra"] ∧ w = "praṇīya") ∨
  (s.root = .ni ∧ s.left = [.preverb "ud"] ∧ w = "unnīya") ∨
  (s.root = .shis ∧ s.left = [.preverb "ud"] ∧ w = "ucchiṣya") ∨
  (s.root = .prach ∧ s.left = [.preverb "ā"] ∧ w = "āpṛcchya") ∨
  (s.root = .siv ∧ s.left = [.preverb "prati"] ∧ w = "pratiṣīvya")

def Yat (s : Source) (w : String) :=
  s.left = [] ∧
    ((s.root = .mr ∧ w = "marya") ∨
     (s.root = .str ∧ s.feminine = true ∧ w = "staryā") ∨
     (s.root = .dhvr ∧ w = "dhvarya") ∨
     (s.root = .khan ∧ w = "khanya"))

def Reading (q : Query) :=
  let s := q.input
  let z := q.result
  s.vedic = true ∧
   ((s.right = none ∧
     ((z.suffix = "ṇyat" ∧ Nyat s z.stem) ∨
      (z.suffix = "kyap" ∧ Kyap s z.stem) ∨
      (z.suffix = "yat" ∧ Yat s z.stem) ∨
      (s.root = .yaj ∧ s.feminine = true ∧ s.left = [.nominal "deva"] ∧
        z = ⟨"ya","devayajyā"⟩))) ∨
    (s.right = some (.karmadharaya "pṛḍa") ∧ s.gold = true ∧ s.root = .ci ∧ s.left = [.preverb "upa"] ∧
      z = ⟨"ṇyat","upacāyyapṛḍa"⟩))

private def gold : Source :=
  { root := .ci,left := [.preverb "upa"],right := some (.karmadharaya "pṛḍa"),gold := true }

-- coverage: 3.1.123 | exactVedic | Generate all seventeen Vedic lexical stems with the marked suffix, both derivations of devahūya, the two feminine restrictions and the gold compound.
-- reading: 3.1.123 | exactVedic | Kāśikā with Nyāsa on the sequence of suffixes, separate ya of devayajyā, both khan outcomes and the restriction of upacāyya before pṛḍa to gold | Lexical dhātu, connected preverbs or nominal, compound type and second member, gold meaning, feminine use, register and proposed suffix and stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactVedic : RuleExact "3.1.123" resolve Reading := by
  refine ⟨?_,⟨⟨gold,⟨"ṇyat","upacāyyapṛḍa"⟩⟩,by decide⟩,
    ⟨⟨{gold with gold := false},⟨"ṇyat","upacāyyapṛḍa"⟩⟩,by decide⟩⟩
  rintro ⟨⟨root,left,right,g,f,v⟩,⟨a,z⟩⟩
  cases root <;>
    simp [resolve,build,item_iff,Reading,Nyat,Kyap,Yat,marked,
      and_assoc,and_left_comm,and_comm,or_comm]
  intro _
  rw [← and_or_left, and_left_comm]

theorem lexicalControls :
    let h : Source := {root := .hve,left := [.nominal "deva"]}
    let d : Source := {root := .yaj,left := [.nominal "deva"],feminine := true}
    let k : Source := {root := .khan}
    resolve ⟨h,⟨"kyap","devahūya"⟩⟩ = true ∧
    resolve ⟨{h with root := .hu},⟨"kyap","devahūya"⟩⟩ = true ∧
    resolve ⟨{h with vedic := false},⟨"kyap","devahūya"⟩⟩ = false ∧
    resolve ⟨d,⟨"ya","devayajyā"⟩⟩ = true ∧
    resolve ⟨d,⟨"yat","devayajyā"⟩⟩ = false ∧
    resolve ⟨{d with feminine := false},⟨"ya","devayajyā"⟩⟩ = false ∧
    resolve ⟨k,⟨"yat","khanya"⟩⟩ = true ∧
    resolve ⟨k,⟨"ṇyat","khānya"⟩⟩ = true ∧
    resolve ⟨k,⟨"yat","khānya"⟩⟩ = false ∧
    resolve ⟨{gold with right := some (.other "pṛḍa")},⟨"ṇyat","upacāyyapṛḍa"⟩⟩ = false ∧
    resolve ⟨{gold with right := none},⟨"ṇyat","upacāyyapṛḍa"⟩⟩ = false :=
  by decide

/-!
## 3.1.42. Optional ām outside the perfect

Follow [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/) and [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.42.htm).
The first four share the same auxiliary. We follow Nyāsa's *tip*
for akaḥ (third singular), in contrast to the *sip* analysis in
Padamañjarī. The fifth requires benedictive liṅ, the sixth luṅ with
jhi. Both pūṅ (pavate) and pūñ (punāti) are admitted. The lexical
keys for sad, jan and ram stand for the individual roots cited by
Nyāsa and ci is cinoti. Vid here is vid of knowing.

The two choices are instructions. Either retain the original finite
construction for ordinary derivation, or form a nonfinite first
member with ām and carry the finite specification over to kṛñ. In
the latter case the main lakāra has disappeared (2.4.81), there is
no second tiṅ on that member. We supply both words before external
sandhi, abstracting away accent. Thus pāvayām + kriyāt is prior to
nasal assimilation. Retention is a decision at this step, not a
second Vedic citation. It leaves e.g. the ordinary production of
acaiṣīt from ci to the regular rules. The corresponding ordinary
derivation outside chandas needs no permission from 3.1.42.

Nyāsa on iti allows further like instances in actual Vedic usage.
I read 'like' here as the same construction with kṛ in the two
tense or mood domains of this rule. Compare [Whitney §1073b](https://en.wikisource.org/wiki/Sanskrit_Grammar_(Whitney)/Chapter_XV).
This leaves the regular perfect and the imperative vid of 3.1.41
in their own domains. In the extension we require positive evidence
for the very inflection in question. There is no inference from one
person to another or from one preverb to another.
-/

inductive Dhatu where
  | sad | jan | ci | ram | puNg | puNy | vid | kr | other (key : String)
  deriving DecidableEq

inductive Formation where
  | plain | causative | other (key : String)
  deriving DecidableEq

structure Verb where
  preverbs : List String
  root : Dhatu
  formation : Formation
  deriving DecidableEq

inductive Mode where
  | aorist | blessing | other (key : String)
  deriving DecidableEq

/-- tiṅ keys identify person, number and pada. -/
structure Slot where
  mode : Mode
  ending : String
  deriving DecidableEq

/-- Accentless normalized characters, with the external word boundary restored. -/
abbrev Sounds := List Char
abbrev Parts := Sounds × Sounds

/-- A corpus word. Its lexical analysis identifies the verbal source
when there is one. The predication index ties words expressing the
same predicate together, independently of surface adjacency. The
morphological annotation identifies a finite slot when present. No
token is marked as an ām form or as an auxiliary. -/
structure Token where
  text : Sounds
  verb : Option Verb
  predicateId : Nat
  finite : Option Slot

structure Citation where
  vedic : Bool
  words : List Token

structure Input where
  vedic : Bool
  verb : Verb
  slot : Slot
  corpus : List Citation := []

def kr : Verb := ⟨[],.kr,.plain⟩

inductive Instruction where
  | retain (v : Verb) (f : Slot)
  | combine (stem suffix : Sounds) (auxiliary : Verb) (f : Slot) (inflected : Sounds)
  deriving DecidableEq

def listed (v : Verb) (f : Slot) : List Parts :=
  let emit := fun (b : Bool) (stem a : String) =>
    if b then [(stem.toList, a.toList)] else []
  let ay := fun (d : Dhatu) (ps : List String) (stem : String) =>
    emit (v == ⟨ps,d,.causative⟩) (stem ++ "ay") "akaḥ"
  if f == ⟨.aorist,"tip"⟩ then
    ay .sad ["abhi","ud"] "abhyutsād" ++ ay .jan ["pra"] "prajan" ++
    ay .ram [] "ram" ++ emit (v == ⟨[],.ci,.plain⟩) ("ci" ++ "k" ++ "ay") "akaḥ"
  else if f == ⟨.aorist,"jhi"⟩ then
    emit (v == ⟨[],.vid,.plain⟩) "vid" "akran"
  else if f == ⟨.blessing,"tip"⟩ then
    emit (v.preverbs.isEmpty && v.formation == .causative &&
      [Dhatu.puNg,.puNy].contains v.root) ("pāv" ++ "ay") "kriyāt"
  else []

/-- Independent inventory in the sūtra's order, giving the entire
first member instead of its base. -/
def Named (v : Verb) (f : Slot) (w a : Sounds) : Prop :=
  (f = ⟨.aorist,"tip"⟩ ∧ a = "akaḥ".toList ∧
    ((v = ⟨["abhi","ud"],.sad,.causative⟩ ∧ w = "abhyutsādayām".toList) ∨
     (v = ⟨["pra"],.jan,.causative⟩ ∧ w = "prajanayām".toList) ∨
     (v = ⟨[],.ci,.plain⟩ ∧ w = "cikayām".toList) ∨
     (v = ⟨[],.ram,.causative⟩ ∧ w = "ramayām".toList))) ∨
  (f = ⟨.blessing,"tip"⟩ ∧ a = "kriyāt".toList ∧
    (v = ⟨[],.puNg,.causative⟩ ∨ v = ⟨[],.puNy,.causative⟩) ∧ w = "pāvayām".toList) ∨
  (f = ⟨.aorist,"jhi"⟩ ∧ a = "akran".toList ∧
    v = ⟨[],.vid,.plain⟩ ∧ w = "vidām".toList)

theorem listed_iff (v : Verb) (f : Slot) (b a : Sounds) :
    (b,a) ∈ listed v f ↔ Named v f (b ++ ['ā','m']) a := by
  have mem (c : Bool) (s z : String) :
      (b,a) ∈ (if c then [(s.toList,z.toList)] else []) ↔
        c = true ∧ b = s.toList ∧ a = z.toList := by cases c <;> simp
  have pu : (v.preverbs = [] ∧ v.formation = .causative) ∧ (v.root = .puNg ∨ v.root = .puNy) ↔
      v = ⟨[],.puNg,.causative⟩ ∨ v = ⟨[],.puNy,.causative⟩ := by
    cases v
    simp
    rw [and_or_left]
    simp only [and_assoc,and_left_comm,and_comm]
  have whole (s : String) : b ++ ['ā','m'] = (s.toList ++ ['ā','m']) ↔ b = s.toList :=
    by simp
  unfold Named
  rw [show "abhyutsādayām".toList = ("abhyutsād" ++ "ay").toList ++ ['ā','m'] by rfl,
      show "prajanayām".toList = ("prajan" ++ "ay").toList ++ ['ā','m'] by rfl,
      show "cikayām".toList = ("ci" ++ "k" ++ "ay").toList ++ ['ā','m'] by rfl,
      show "ramayām".toList = ("ram" ++ "ay").toList ++ ['ā','m'] by rfl,
      show "pāvayām".toList = ("pāv" ++ "ay").toList ++ ['ā','m'] by rfl,
      show "vidām".toList = "vid".toList ++ ['ā','m'] by rfl]
  simp only [whole]
  by_cases h : f = ⟨.aorist,"tip"⟩
  · subst f
    simp [listed,mem]
    constructor
    · rintro (⟨hv,hb,ha⟩ | ⟨hv,hb,ha⟩ | ⟨hv,hb,ha⟩ | ⟨hv,hb,ha⟩)
      · exact ⟨ha,.inl ⟨hv,hb⟩⟩
      · exact ⟨ha,.inr (.inl ⟨hv,hb⟩)⟩
      · exact ⟨ha,.inr (.inr (.inr ⟨hv,hb⟩))⟩
      · exact ⟨ha,.inr (.inr (.inl ⟨hv,hb⟩))⟩
    · rintro ⟨ha, ⟨hv,hb⟩ | ⟨hv,hb⟩ | ⟨hv,hb⟩ | ⟨hv,hb⟩⟩
      · exact .inl ⟨hv,hb,ha⟩
      · exact .inr (.inl ⟨hv,hb,ha⟩)
      · exact .inr (.inr (.inr ⟨hv,hb,ha⟩))
      · exact .inr (.inr (.inl ⟨hv,hb,ha⟩))
  by_cases j : f = ⟨.aorist,"jhi"⟩
  · subst f
    simp [listed,mem,and_assoc,and_comm,and_left_comm]
  by_cases k : f = ⟨.blessing,"tip"⟩
  · subst f
    simp [listed,mem,pu]
    simp only [and_assoc,and_left_comm,and_comm]
  simp [listed,h,j,k]


/-! A witness is found by scanning a whole citation. Candidate words
must be consecutive, without conflating two predications. Strip
the final two sounds from the first and reconstruct both to check
the ending. Only a nonempty remainder may serve as the base.

As with other corpus tests, the token readings and their finite
inflections must be independently correct. Orthography, lexical
disambiguation, segmentation and syntactic analysis of Vedic texts
are upstream. An absent witness in a partial corpus establishes no
prohibition. No amount of ordinary Sanskrit evidence suffices here.
-/

def adjacent : List Token → List (Token × Token)
  | x :: y :: xs => (x,y) :: adjacent (y :: xs)
  | _ => []

theorem adjacent_iff (x y : Token) (ws : List Token) :
    (x,y) ∈ adjacent ws ↔ ∃ pre post, ws = pre ++ x :: y :: post := by
  induction ws with
  | nil => simp [adjacent]
  | cons z zs ih =>
    constructor
    · intro h
      cases zs with
      | nil => simp [adjacent] at h
      | cons u us =>
        rw [adjacent,List.mem_cons] at h
        rcases h with e|tail
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          exact ⟨[],_,rfl⟩
        · obtain ⟨pre,post,hp⟩ := ih.mp tail
          exact ⟨z :: pre,post,congrArg (z :: ·) hp⟩
    · rintro ⟨pre,post,h⟩
      cases pre with
      | nil =>
        rw [h,List.nil_append,adjacent]
        exact List.mem_cons_self ..
      | cons a as =>
        obtain ⟨_,h'⟩ := List.cons.inj h
        have tail := ih.mpr ⟨as,post,h'⟩
        cases zs with
        | nil => simp [adjacent] at tail
        | cons u us =>
          rw [adjacent]
          exact List.mem_cons_of_mem _ tail

def recognize (i : Input) (x y : Token) : List Parts :=
  let b := (x.text.reverse.drop 2).reverse
  if x.verb == some i.verb && x.finite.isNone && y.verb == some kr &&
      y.finite == some i.slot && x.predicateId == y.predicateId &&
      !b.isEmpty && !y.text.isEmpty && b ++ ['ā','m'] == x.text then
    [(b,y.text)] else []

def Evidence (i : Input) (b a : Sounds) : Prop :=
  (i.slot.mode = .aorist ∨ i.slot.mode = .blessing) ∧ b ≠ [] ∧ a ≠ [] ∧
  ∃ c ∈ i.corpus, c.vedic = true ∧ ∃ pre post n,
    c.words = pre ++
      ⟨b ++ ['ā','m'],some i.verb,n,none⟩ ::
      ⟨a,some kr,n,some i.slot⟩ :: post

def more (i : Input) : List Parts :=
  if i.slot.mode == .aorist || i.slot.mode == .blessing then
    (i.corpus.filter (·.vedic)).flatMap fun c =>
      (adjacent c.words).flatMap fun p => recognize i p.1 p.2
  else []

theorem recognize_iff (i : Input) (x y : Token) (b a : Sounds) :
    (b,a) ∈ recognize i x y ↔
    b ≠ [] ∧ a ≠ [] ∧ ∃ n,
      x = ⟨b ++ ['ā','m'],some i.verb,n,none⟩ ∧ y = ⟨a,some kr,n,some i.slot⟩ := by
  constructor
  · unfold recognize
    dsimp only
    split
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
        Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨hx,hf⟩,hy⟩,hg⟩,hn⟩,hb⟩,ha⟩,ht⟩
      rw [List.mem_singleton]
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨hb,ha,x.predicateId,?_,?_⟩
      · rw [ht,←hx,←hf]
      · rw [hn,←hy,←hg]
    next => simp
  · rintro ⟨hb,ha,n,rfl,rfl⟩
    simp [recognize,hb,ha,List.reverse_append]

theorem more_iff (i : Input) (b a : Sounds) :
    (b,a) ∈ more i ↔ Evidence i b a := by
  unfold more
  split
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    simp only [List.mem_flatMap,List.mem_filter,recognize_iff]
    constructor
    · rintro ⟨c,⟨hc,hv⟩,⟨x,y⟩,hp,hb,ha,n,hx,hy⟩
      obtain ⟨pre,post,he⟩ := (adjacent_iff _ _ _).mp hp
      simp only at hx hy
      exact ⟨h,hb,ha,c,hc,hv,pre,post,n,by rw [he,hx,hy]⟩
    · rintro ⟨_,hb,ha,c,hc,hv,pre,post,n,he⟩
      refine ⟨c,⟨hc,hv⟩,_,(adjacent_iff _ _ _).mpr ⟨pre,post,he⟩,hb,ha,n,rfl,rfl⟩
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    simp [Evidence,h]


structure Offer where
  input : Input
  output : Instruction

def offer (q : Offer) :=
  let i := q.input
  i.vedic && (listed i.verb i.slot ++ more i).any fun p =>
    q.output == .retain i.verb i.slot ||
    q.output == .combine p.1 "ām".toList kr i.slot p.2

def OptionalAm (q : Offer) : Prop :=
  let i := q.input
  i.vedic = true ∧ ∃ b a,
    (Named i.verb i.slot (b ++ ['ā','m']) a ∨ Evidence i b a) ∧
    (q.output = .combine b ['ā','m'] ⟨[],.kr,.plain⟩ i.slot a ∨
     q.output = .retain i.verb i.slot)

private def vidPl : Input :=
  { vedic := true, verb := ⟨[],.vid,.plain⟩, slot := ⟨.aorist,"jhi"⟩ }

private def periphrasis (i : Input) (b a : String) : Offer :=
  ⟨i,.combine b.toList "ām".toList kr i.slot a.toList⟩

-- coverage: 3.1.42 | exactPeriphrastic | In chandas choose retention or main ām with the inflected kṛ auxiliary for all six citations and matching additional attested luṅ or benedictive instances.
-- reading: 3.1.42 | exactPeriphrastic | Kāśikā with Nyāsa's tip for akaḥ, both pū roots, and iti for observed like constructions with the same tense or mood range. Optionality continues from 3.1.41 | Vedic register, root identity with ordered preverbs and formation, lakāra and tiṅ, independently segmented and analysed usage with predication indices, proposed operation before external sandhi | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.42.htm
theorem exactPeriphrastic : RuleExact "3.1.42" offer OptionalAm := by
  refine ⟨?_,⟨periphrasis vidPl "vid" "akran",by decide⟩,
    ⟨periphrasis vidPl "ved" "akran",by decide⟩⟩
  intro q
  simp only [offer,OptionalAm,Bool.and_eq_true,List.any_eq_true,List.mem_append,
    Bool.or_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨b,a⟩,h,hout⟩
    exact ⟨b,a,(or_congr (listed_iff ..) (more_iff ..)).mp h,hout.symm⟩
  · rintro ⟨b,a,h,hout⟩
    exact ⟨(b,a),(or_congr (listed_iff ..) (more_iff ..)).mpr h,hout.symm⟩

theorem verbalControls :
    let p : Input := {vedic := true, verb := ⟨[],.puNg,.causative⟩, slot := ⟨.blessing,"tip"⟩}
    let c : Input := {vedic := true, verb := ⟨[],.ci,.plain⟩, slot := ⟨.aorist,"tip"⟩}
    offer (periphrasis p "pāvay" "kriyāt") = true ∧
    offer (periphrasis {p with verb := ⟨[],.puNy,.causative⟩} "pāvay" "kriyāt") = true ∧
    offer (periphrasis {p with slot := c.slot} "pāvay" "akaḥ") = false ∧
    offer (periphrasis c "cikay" "akaḥ") = true ∧
    offer ⟨c,.retain c.verb c.slot⟩ = true ∧
    offer (periphrasis {c with verb := ⟨[],.ci,.causative⟩} "cikay" "akaḥ") = false ∧
    offer (periphrasis {c with slot := ⟨.aorist,"sip"⟩} "cikay" "akaḥ") = false ∧
    offer (periphrasis {vidPl with vedic := false} "vid" "akran") = false ∧
    offer (periphrasis vidPl "vid" "akaḥ") = false ∧
    offer (periphrasis {vidPl with slot := c.slot} "vid" "akaḥ") = false :=
  by decide

/-! [Maitrāyaṇī Saṃhitā 3.6.5](https://vaidhikadharma.org/iast/maitrayani-samhita/kanda-3/prapathaka-6/)
has pratiṣṭhāpayām akaḥ, outside the six. Compare Whitney §1073b.
The predication index 7 is local to this extract. The other variants
in the rejection tests below are perturbations, not textual claims. -/

private def establish : Verb := ⟨["prati"],.other "sthā",.causative⟩
private def mainWord : Token := ⟨"pratiṣṭhāpayām".toList,some establish,7,none⟩
private def following : Token := ⟨"akaḥ".toList,some kr,7,some ⟨.aorist,"tip"⟩⟩

private def passage (v : Bool) (x y : Token) : Input :=
  { vedic := true, verb := establish, slot := ⟨.aorist,"tip"⟩,
    corpus := [⟨v,[⟨"yajñam".toList,none,7,none⟩,x,y]⟩] }

theorem usageControls :
    let test := fun i => offer (periphrasis i "pratiṣṭhāpay" "akaḥ")
    let i := passage true mainWord following
    test i = true ∧
    offer ⟨i,.retain i.verb i.slot⟩ = true ∧
    test {i with corpus := []} = false ∧
    test {i with verb := {establish with preverbs := []}} = false ∧
    test {i with slot := ⟨.aorist,"jhi"⟩} = false ∧
    test (passage false mainWord following) = false ∧
    test (passage true mainWord {following with predicateId := 8}) = false ∧
    test (passage true mainWord {following with verb := none}) = false ∧
    test (passage true {mainWord with text := "pratiṣṭhāpayam".toList} following) = false ∧
    offer (periphrasis i "pratiṣṭhāpay" "akran") = false :=
  by decide

end Panini.Certified.VedicGerundives

