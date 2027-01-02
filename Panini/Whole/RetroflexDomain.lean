import Panini.Whole.PrefixStack
import Panini.Certified.SibilantLimits
import Panini.Certified.Consonants

/-!
# What can change at this s?

Two views of an analysed internal boundary in continuous speech.
For the lexical view, return the **right member** only. Its initial
s is given, the next sound is internal, and the rest is normalized
IAST. In the heads considered here the only following dentals are
t, th and n. Keep the lexical left key even through changes on the
left, e.g. jyotis. We never attempt to pronounce that side. For the
five fixed stems use the literal two-part citation before inflection.
Check a prediction about their recorded spelling against the fixed
entries. This does not derive nipātanas by applying 8.4 early.

The other view starts with the middle sīdhvam piece as in
Derivation.LingEndings.benediction. Take the aṅga and iṭ analysis
as given. The two changing consonants see different left contexts.
Only an actual ṣīdhvam piece enters the ḍh prescriptions here.

Readings and diagnostics follow Certified.Retroflexion (8.3.77–94),
Certified.SibilantLimits (8.3.59), Certified.Consonants (8.4.41)
and Batch.B195. See the Kāśikā at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.78.htm .

This is a positive fragment. An empty list gives no ruling on other
sources or on possible retention elsewhere. Lexical provenance,
readings and the alignment of lexical keys with current segments
are supplied. Use the prādi action analysis of PrefixStack with no
competing particle designation. No external sandhi, other contacts,
general derivation of vocalization, inflection or accent.
-/

namespace Panini.Whole.RetroflexDomain

open Batch Certified Retroflexion

/-! ## The same following sound on the two readings of a name -/

def onset (b : Bool) : Sound := if b then .«ṣ» else .s

def contact (b : Bool) (src z : Sound) : Consonants.Contact :=
  ⟨src,onset b,true,.internal,false,z⟩

def following (b : Bool) : List Char → List Char
  | 't' :: 'h' :: xs =>
    (if Consonants.runRetro (contact b .th .«ṭh») then 'ṭ' else 't') :: 'h' :: xs
  | 't' :: xs =>
    (if Consonants.runRetro (contact b .t .«ṭ») then 'ṭ' else 't') :: xs
  | 'n' :: xs =>
    (if Consonants.runRetro (contact b .n .«ṇ») then 'ṇ' else 'n') :: xs
  | xs => xs

def expected : List Char → List Char
  | 't' :: xs => 'ṭ' :: xs
  | 'n' :: xs => 'ṇ' :: xs
  | xs => xs

theorem contact_iff (b : Bool) (src z : Sound) :
    Consonants.runRetro (contact b src z) = true ↔
      b = true ∧ Consonants.matchesRow .retroflex src z := by
  rw [Consonants.exactRetroflex.iff_spec]
  cases b <;> simp [Consonants.retroSpec,Consonants.veto42,Consonants.veto43,contact,onset]

theorem following_eq (b : Bool) (xs : List Char) :
    following b xs = if b then expected xs else xs := by
  have ht : Consonants.matchesRow .retroflex .t .«ṭ» := by
    unfold Consonants.matchesRow
    decide
  have hh : Consonants.matchesRow .retroflex .th .«ṭh» := by
    unfold Consonants.matchesRow
    decide
  have hn : Consonants.matchesRow .retroflex .n .«ṇ» := by
    unfold Consonants.matchesRow
    decide
  unfold following
  split
  · cases b <;> simp [contact_iff,hh,expected]
  · cases b <;> simp [contact_iff,ht,expected]
  · cases b <;> simp [contact_iff,hn,expected]
  · rename_i ys _ t n
    cases b
    · rfl
    · simp only [if_true]
      unfold expected
      split <;> first | rfl | exact (t _ rfl).elim | exact (n _ rfl).elim

def write (b : Bool) (post : String) :=
  String.mk ((if b then 'ṣ' else 's') :: following b post.toList)

def plain (post : String) := String.mk ('s' :: post.toList)
def marked (post : String) := String.mk ('ṣ' :: expected post.toList)

theorem write_eq (b : Bool) (post : String) :
    write b post = if b then marked post else plain post := by
  cases b <;> simp [write,following_eq,marked,plain]

/-! ## A single window with lexical and current segment analyses

Node numbers identify the formation containing each part. The last
preverb and its predecessor have their own dependencies on the action.
A reduced form of as, for example, has the key "as" and post "yāt".
The right window of 87 needs only the y/vowel distinction. Collapse
other onsets to the non-trigger class. -/

structure Frame where
  left : Stack.Token
  prior : Stack.Token := {word := ""}
  node : Nat := 0
  leftHost : Nat := 0
  gap : List String := []
  priorGap : List Gap := []
  compound : Bool := false
  key : String
  post : String
  edge : List Letter := []
  isName : Bool := false
  sound : Bool := false
  vocal : Vocalization := .absent
  skill : Bool := false
  meaning : Use := .other
  root : String := ""
  affix : String := ""

def look : List Char → List Letter
  | [] => []
  | 'y' :: _ => [lit .y]
  | 'a' :: _ => [lit .a]
  | 'ā' :: _ => [.simple .aa]
  | 'i' :: _ => [lit .i]
  | 'ī' :: _ => [.simple .ii]
  | 'u' :: _ => [lit .u]
  | 'ū' :: _ => [.simple .uu]
  | 'ṛ' :: _ => [lit .«ṛ»]
  | 'ṝ' :: _ => [.simple .rr]
  | 'ḷ' :: _ => [lit .«ḷ»]
  | 'e' :: _ => [lit .e]
  | 'o' :: _ => [lit .o]
  | _ => [.other]

def site (x : Frame) (b : Bool) : Site :=
  {before := x.edge, after := look x.post.toList,
   out := x.edge ++ lit (onset b) :: look x.post.toList}

theorem changed (x : Frame) (b : Bool) : Result (site x b) .«ṣ» ↔ b = true := by
  cases b <;> simp [Result,site,lit,onset]

theorem either (x : Frame) (b : Bool) : Both (site x b) := by
  cases b
  · exact .inr rfl
  · exact .inl rfl

def prep (s : String) : Preverb :=
  if s = "vi" then .vi else if s = "nis" then .nis else if s = "abhi" then .abhi else .other

def verb (s : String) : Verb :=
  if s = "skabh" then .skabh else if s = "stan" then .stan else if s = "as" then .«as»
  else .other

theorem preps (s : String) :
    (prep s = .vi ↔ s = "vi") ∧ (prep s = .nis ↔ s = "nis") ∧
    (prep s = .abhi ↔ s = "abhi") := by
  unfold prep
  repeat first | split | simp_all

theorem verbs (s : String) :
    (verb s = .skabh ↔ s = "skabh") ∧ (verb s = .stan ↔ s = "stan") ∧
    (verb s = .«as» ↔ s = "as") := by
  unfold verb
  repeat first | split | simp_all

def action (x : Frame) : Particles.Action :=
  ⟨x.node,if x.key = "as" then .as else .other x.key,false⟩

def prefixed (x : Frame) (b : Bool) : Prefixed :=
  {site := site x b, prep := prep x.left.word, root := verb x.key,
   isUpasarga := Stack.marked (action x) x.left, governor := x.node, stem := x.node,
   between := x.gap.map fun _ => .intervening}

def pair (x : Frame) (b : Bool) : Pair :=
  {site := site x b, first := x.left.word, second := x.key, interveners := x.gap,
   compound := x.compound}

def deriv (x : Frame) (b : Bool) : Derivative :=
  {pair := pair x b, leftHost := x.leftHost, rightHost := x.node,
   vocalization := x.vocal, skill := x.skill}

def being (x : Frame) (b : Bool) : Being :=
  {parsed := prefixed x b, preceding := x.edge, pradus := x.left.word == "prādus"}

def name (x : Frame) (b : Bool) : Retroflexion.Name :=
  {parsed := prefixed x b, prior := prep x.prior.word, priorGovernor := x.node,
   priorUpasarga := Stack.marked (action x) x.prior, priorGap := x.priorGap,
   isName := x.isName, denotesSound := x.sound}

/-- Derivational and compound grants use distinct kinds of constituency. -/
def nominal (x : Frame) (b : Bool) :=
  finger (pair x b) || lightLife (pair x b) || sleep (deriv x b) || bathe (deriv x b)

def Compound (x : Frame) :=
  x.compound = true ∧
    ((x.left.word = "aṅguli" ∧ x.key = "saṅga") ∨
      ((x.left.word = "jyotis" ∨ x.left.word = "āyus") ∧ x.key = "stoma"))

def Derived (x : Frame) :=
  x.leftHost = x.node ∧
    (((x.left.word = "su" ∨ x.left.word = "vi" ∨ x.left.word = "nis" ∨ x.left.word = "dus") ∧
      ((x.key = "svap" ∧ x.vocal = .vToU) ∨ x.key = "sūti" ∨ x.key = "sama")) ∨
    ((x.left.word = "ni" ∨ x.left.word = "nadī") ∧ x.key = "snā" ∧ x.skill = true))

theorem nominal_iff (x : Frame) (b : Bool) :
    nominal x b = true ↔ x.gap = [] ∧ (Compound x ∨ Derived x) ∧ b = true := by
  simp only [nominal,Bool.or_eq_true,exactFinger.iff_spec,exactLightLife.iff_spec,
    exactSleep.iff_spec,exactBathe.iff_spec,FingerSpec,LightLifeSpec,SleepSpec,BatheSpec,
    Joined,Within,Adjacent,deriv,pair,changed,show Input (site x b) .s from ⟨rfl,rfl,rfl⟩,
    Compound,Derived]
  by_cases hg : x.gap = [] <;> cases b <;> simp [hg,and_or_left,or_assoc,and_assoc,site]

def verbal (x : Frame) (b : Bool) :=
  propUp (prefixed x b) || be (being x b) || soundName (name x b)

def LinkedTo (x : Frame) (p : Stack.Token) :=
  Stack.Member p ∧ x.node ∈ p.related

def Required (x : Frame) :=
  (LinkedTo x x.left ∧ x.left.word = "vi" ∧ x.key = "skabh") ∨
  (x.key = "as" ∧
    ((LinkedTo x x.left ∧ Governs x.edge.reverse) ∨ x.left.word = "prādus") ∧
    YAc (look x.post.toList))

def Optional (x : Frame) :=
  LinkedTo x x.prior ∧ x.prior.word = "abhi" ∧ x.priorGap = [] ∧
  LinkedTo x x.left ∧ x.left.word = "nis" ∧ x.key = "stan" ∧
  x.isName = true ∧ x.sound = true

theorem verbal_iff (x : Frame) (b : Bool) :
    verbal x b = true ↔ x.gap = [] ∧ ((Required x ∧ b = true) ∨ Optional x) := by
  simp only [verbal,Bool.or_eq_true,exactPropUp.iff_spec,exactBe.iff_spec,
    exactSoundName.iff_spec,PropUpSpec,BeSpec,SoundNameSpec,Linked,being,name,prefixed,
    changed,show Input (site x b) .s from ⟨rfl,rfl,rfl⟩,either,
    Stack.marked_iff,action,List.map_eq_nil_iff,beq_iff_eq,
    (preps _).1,(preps _).2.1,(preps _).2.2,(verbs _).1,(verbs _).2.1,(verbs _).2.2,
    Required,Optional,LinkedTo]
  by_cases hg : x.gap = [] <;> cases b <;> simp [hg,and_or_left,or_assoc,and_assoc,site]

/-! ## Does the cluster prediction agree with the five fixed stems?

Use the same post-s material twice. First it identifies the *dental*
entry. Then it gives the whole candidate checked by the prescription.
A rejected meaning or unattached component cannot borrow the spellings.
-/

def citation (x : Frame) : Fixed :=
  {left := x.left.word, right := plain x.post,
   sameStem := x.leftHost == x.node && x.gap.isEmpty,
   meaning := x.meaning, root := x.root, affix := x.affix,
   out := x.left.word ++ write true x.post}

def recorded (x : Frame) : Bool :=
  let q := citation x
  thread q || founder q || leader q || seat q || metre q

def Listed (x : Frame) :=
  x.leftHost = x.node ∧
  ((x.left.word = "prati" ∧ x.post = "nāta" ∧ x.meaning = .sutra) ∨
   (x.left.word = "kapi" ∧ x.post = "thala" ∧ x.meaning = .lineageFounder) ∨
   (x.left.word = "pra" ∧ x.post = "tha" ∧ x.meaning = .leading) ∨
   (x.left.word = "vi" ∧ x.post = "tara" ∧ x.root = "stṛ" ∧
     (x.meaning = .tree ∨ x.meaning = .seat)) ∨
   (x.left.word = "vi" ∧ x.post = "tāra" ∧ x.root = "stṛ" ∧
     x.affix = "ghañ" ∧ x.meaning = .metreName))

theorem entry_iff (x : Frame) (l r : String) :
    Entry (citation x) l (plain r) ↔
      x.leftHost = x.node ∧ x.gap = [] ∧ x.left.word = l ∧ x.post = r := by
  simp [Entry,citation,plain,and_assoc]
  intro _ _ _
  exact ⟨String.ext,congrArg String.data⟩

-- connects: Panini.Certified.Retroflexion | Panini.Certified.Consonants | recorded_iff | Predict the full output of each fixed stem from the dental cluster and prove that no lexical or semantic restriction is lost.
theorem recorded_iff (x : Frame) :
    recorded x = true ↔ x.gap = [] ∧ Listed x := by
  simp only [recorded,Bool.or_eq_true,exactThread.iff_spec,exactFounder.iff_spec,
    exactLeader.iff_spec,exactSeat.iff_spec,exactMetre.iff_spec,
    ThreadSpec,FounderSpec,LeaderSpec,SeatSpec,MetreSpec]
  rw [show "snāta" = plain "nāta" from rfl,show "sthala" = plain "thala" from rfl,
    show "stha" = plain "tha" from rfl,show "stara" = plain "tara" from rfl,
    show "stāra" = plain "tāra" from rfl]
  rw [entry_iff x "prati" "nāta",entry_iff x "kapi" "thala",entry_iff x "pra" "tha",
    entry_iff x "vi" "tara",entry_iff x "vi" "tāra"]
  simp only [citation,write_eq,if_true,Listed]
  by_cases h : x.gap = [] <;> by_cases j : x.leftHost = x.node <;>
    simp [h,j,or_assoc,and_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  all_goals
    refine and_congr_right fun l => and_congr_right fun r => ?_
    rw [l,r]
    simp [
      show "prati" ++ marked "nāta" = "pratiṣṇāta" from rfl,
      show "kapi" ++ marked "thala" = "kapiṣṭhala" from rfl,
      show "pra" ++ marked "tha" = "praṣṭha" from rfl,
      show "vi" ++ marked "tara" = "viṣṭara" from rfl,
      show "vi" ++ marked "tāra" = "viṣṭāra" from rfl]

def permit (x : Frame) (b : Bool) :=
  nominal x b || verbal x b || (b && recorded x)

def run (x : Frame) : List String :=
  ([false,true].filter (permit x)).map fun b => write b x.post

def License (x : Frame) := Compound x ∨ Derived x ∨ Required x ∨ Optional x ∨ Listed x

/-- Invert the *spelling*, without guessing a rule number or the
intermediate s. The only dental reading needs the two linked prefixes. -/
def Reading (x : Frame) (w : String) :=
  x.gap = [] ∧
    ((Optional x ∧ w = plain x.post) ∨ (License x ∧ w = marked x.post))

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Retroflexion | run_iff | Both abhi and nis must be designated for the same event before the two stan readings survive.
-- connects: Panini.Certified.Retroflexion | Panini.Certified.Consonants | run_iff | Read off the entire right member after the lexical decision and following dental contact, including unchanged stan and fixed clusters.
theorem run_iff (x : Frame) (w : String) : w ∈ run x ↔ Reading x w := by
  simp only [run,List.mem_map,List.mem_filter,permit,Bool.or_eq_true,
    Bool.and_eq_true,nominal_iff,verbal_iff,recorded_iff,write_eq,Reading,License]
  by_cases h : x.gap = [] <;> simp [h,Bool.exists_bool,or_assoc,eq_comm]

/-- Ambiguity of actual spellings requires the sound-name use. No
coincidence of two mandatory analyses can itself produce a second word. -/
theorem ambiguity (x : Frame) :
    (∃ u ∈ run x, ∃ v ∈ run x, u ≠ v) ↔ x.gap = [] ∧ Optional x := by
  simp only [run_iff,Reading]
  constructor
  · rintro ⟨u,⟨h,hu⟩,v,⟨_,hv⟩,ne⟩
    refine ⟨h,?_⟩
    rcases hu with ⟨ho,_⟩ | ⟨_,rfl⟩
    · exact ho
    rcases hv with ⟨ho,_⟩ | ⟨_,rfl⟩
    · exact ho
    exact (ne rfl).elim
  · rintro ⟨h,ho⟩
    have yes : License x := .inr (.inr (.inr (.inl ho)))
    refine ⟨_,⟨h,.inl ⟨ho,rfl⟩⟩,_,⟨h,.inr ⟨yes,rfl⟩⟩,?_⟩
    simp [plain,marked]

/-! ## Two sites in the same ending

An augmented ending puts i in the window for s. We recover the
contact before iṭ for the second test, retaining the current s/ṣ and
long ī in the string. On this view we keep the dental where neither
of the two prescriptions on dh applies.
-/

def front (xs : List Letter) (aug : Bool) :=
  if aug then xs ++ [lit .i] else xs

def vam := [lit .v,lit .a,lit .m]

def firstTest (xs : List Letter) (aug : Bool) : SibilantLimits.Source :=
  let before := front xs aug
  let after := Letter.simple .ii :: lit .dh :: vam
  {inAffix := true, site := {before,after,out := before ++ lit .«ṣ» :: after}}

def initial (xs : List Letter) (aug : Bool) := SibilantLimits.suffixS (firstTest xs aug)

theorem initial_iff (xs : List Letter) (aug : Bool) :
    initial xs aug = true ↔ aug = true ∨ Governs xs.reverse := by
  rw [initial,SibilantLimits.exactSuffixS.iff_spec]
  cases aug
  · simp [SibilantLimits.SuffixSSpec,SibilantLimits.Triggered,Input,Result,firstTest,front]
  · have hi : Governs (lit .i :: xs.reverse) :=
      .inl ⟨_,_,rfl,.i,by simp,rfl⟩
    simp [SibilantLimits.SuffixSSpec,SibilantLimits.Triggered,Input,Result,firstTest,front,hi]

/-- The direct iṇ condition is strictly narrower than the s trigger.
No extra hypothesis that ṣī was obtained is needed for an iṇ final. -/
theorem reaches (xs : List Letter) (aug : Bool) (h : InEnd xs) :
    initial xs aug = true := by
  rw [initial_iff]
  obtain ⟨p,he,z,hz,hr⟩ := h
  have hd : xs.reverse.head? = some p := by rwa [List.head?_reverse]
  obtain ⟨ys,hy⟩ := List.head?_eq_some_iff.mp hd
  refine .inr (.inl ⟨p,ys,hy,z,?_,hr⟩)
  exact List.mem_append_left velars hz

def aspirate (b : Bool) : Sound := if b then .«ḍh» else .dh

def trial (xs : List Letter) (aug b : Bool) : Endings :=
  let sib := initial xs aug
  let before := front xs aug ++ [lit (onset sib),.simple .ii]
  {site := {before,focus := lit .dh,after := vam,out := before ++ lit (aspirate b) :: vam},
   owner := if sib then .shidhvam else .other, left := xs,
   contact := if aug then .it else .anga}

def grant (xs : List Letter) (aug b : Bool) :=
  retroDh (trial xs aug b) || itDh (trial xs aug b)

theorem grant_iff (xs : List Letter) (aug b : Bool) :
    grant xs aug b = true ↔ InEnd xs ∧ (aug = true ∨ b = true) := by
  simp only [grant,Bool.or_eq_true,exactRetroDh.iff_spec,exactItDh.iff_spec,
    RetroDhSpec,ItDhSpec,Input,DentalEnding,Result,trial]
  by_cases h : InEnd xs
  · have h' := reaches xs aug h
    cases aug <;> cases b <;> simp_all [aspirate,lit]
  · simp [h]

def ending (xs : List Letter) (aug : Bool) : List (List Letter) :=
  ([false,true].filter fun b =>
    grant xs aug b || (!b && !grant xs aug true)).map fun b => (trial xs aug b).site.out

/-- Reference strings with no intermediate site, proposal, or
assumption about a successful ṣ test. -/
def Ending (xs : List Letter) (aug : Bool) (w : List Letter) :=
  ∃ z : Sound,
    ((z = .«ṣ» ∧ (aug = true ∨ Governs xs.reverse)) ∨
     (z = .s ∧ aug = false ∧ ¬ Governs xs.reverse)) ∧
    ((InEnd xs ∧ w = front xs aug ++ [lit z,.simple .ii,lit .«ḍh»,lit .v,lit .a,lit .m]) ∨
     ((aug = true ∨ ¬ InEnd xs) ∧
      w = front xs aug ++ [lit z,.simple .ii,lit .dh,lit .v,lit .a,lit .m]))

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Retroflexion | ending_iff | Prove that every direct iṇ trigger already produced ṣ and separate the obligatory, optional and unlicensed ḍh at that very ending.
theorem ending_iff (xs : List Letter) (aug : Bool) (w : List Letter) :
    w ∈ ending xs aug ↔ Ending xs aug w := by
  have first (z : Sound) :
      ((z = .«ṣ» ∧ (aug = true ∨ Governs xs.reverse)) ∨
       (z = .s ∧ aug = false ∧ ¬ Governs xs.reverse)) ↔
      z = onset (initial xs aug) := by
    rw [show (aug = false ∧ ¬ Governs xs.reverse) ↔
        ¬ (aug = true ∨ Governs xs.reverse) by simp,← initial_iff]
    cases initial xs aug <;> simp [onset]
  have no : (!grant xs aug true) = true ↔ ¬ InEnd xs := by
    rw [Bool.not_eq_true',← Bool.not_eq_true,grant_iff]
    simp
  simp only [Ending,first,exists_eq_left]
  simp only [ending,List.mem_map,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,
    no,grant_iff]
  cases aug <;> by_cases h : InEnd xs <;>
    simp [h,Bool.exists_bool,trial,vam,aspirate] <;>
    first | exact eq_comm | exact or_comm.trans (or_congr eq_comm eq_comm)

/-! ## Contrasts from the cited readings

The windows below end at the chosen right component. In particular
the vowel and t of supta are preserved and the initial t of stoma
changes independently of any treatment of a preceding s.
-/

def skabh : Frame :=
  {left := {word := "vi",related := [0]},key := "skabh",post := "kabh"}

def noise : Frame :=
  {prior := {word := "abhi",related := [0]},left := {word := "nis",related := [0]},
   key := "stan",post := "tan",isName := true,sound := true}

def asti : Frame :=
  {left := noise.prior,key := "as",post := "yāt",edge := [lit .a,lit .bh,lit .i]}

theorem action_contrasts :
    run skabh = ["ṣkabh"] ∧
    run {skabh with left := {word := "vi",related := [1]}} = [] ∧
    run noise = ["stan","ṣṭan"] ∧
    run {noise with prior := {noise.prior with related := [1]}} = [] ∧
    run {noise with prior := noise.left,left := noise.prior} = [] ∧
    run {noise with isName := false} = [] ∧
    run {noise with priorGap := [.copy]} = [] ∧
    run asti = ["ṣyāt"] ∧ run {asti with post := "taḥ"} = [] ∧
    run {asti with left := {word := "prādus"},edge := []} = ["ṣyāt"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def stoma : Frame :=
  {left := {word := "jyotis"},key := "stoma",post := "toma",compound := true}

def fingerJoin : Frame :=
  {left := {word := "aṅguli"},key := "saṅga",post := "aṅga",compound := true}

def sleepJoin : Frame :=
  {left := {word := "vi"},key := "svap",post := "upta",vocal := .vToU}

def bathing : Frame :=
  {left := {word := "nadī"},key := "snā",post := "nā",skill := true}

theorem membership_contrasts :
    run stoma = ["ṣṭoma"] ∧
    run {stoma with left := {word := "āyus"},key := "stut",post := "tut"} = [] ∧
    run fingerJoin = ["ṣaṅga"] ∧ run {fingerJoin with compound := false} = [] ∧
    run sleepJoin = ["ṣupta"] ∧ run {sleepJoin with vocal := .absent} = [] ∧
    run bathing = ["ṣṇā"] ∧ run {bathing with skill := false} = [] ∧
    run {bathing with leftHost := 1} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def namedStem (l body : String) (meaning : Use) : Frame :=
  {left := {word := l},key := plain body,post := body,meaning}

def metreName : Frame :=
  {namedStem "vi" "tāra" .metreName with root := "stṛ",affix := "ghañ"}

theorem fixed_contrasts :
    run (namedStem "prati" "nāta" .sutra) = ["ṣṇāta"] ∧
    run (namedStem "kapi" "thala" .lineageFounder) = ["ṣṭhala"] ∧
    run (namedStem "pra" "tha" .leading) = ["ṣṭha"] ∧
    run (namedStem "pra" "tha" .measure) = [] ∧
    run {namedStem "vi" "tara" .seat with root := "stṛ"} = ["ṣṭara"] ∧
    run metreName = ["ṣṭāra"] ∧ run {metreName with affix := ""} = [] ∧
    run {metreName with meaning := .seat} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Windows after cy-o, pa-k and la-v. In the last control, the
inserted i cannot count as the iṇ immediately before itself. -/
theorem endings :
    ending [lit .c,lit .y,lit .o] false =
      [[lit .c,lit .y,lit .o,lit .«ṣ»,.simple .ii,lit .«ḍh»,lit .v,lit .a,lit .m]] ∧
    ending [lit .p,lit .a,lit .k] false =
      [[lit .p,lit .a,lit .k,lit .«ṣ»,.simple .ii,lit .dh,lit .v,lit .a,lit .m]] ∧
    ending [lit .l,lit .a,lit .v] true =
      [[lit .l,lit .a,lit .v,lit .i,lit .«ṣ»,.simple .ii,lit .dh,lit .v,lit .a,lit .m],
       [lit .l,lit .a,lit .v,lit .i,lit .«ṣ»,.simple .ii,lit .«ḍh»,lit .v,lit .a,lit .m]] ∧
    ending [lit .s] true =
      [[lit .s,lit .i,lit .«ṣ»,.simple .ii,lit .dh,lit .v,lit .a,lit .m]] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.RetroflexDomain
