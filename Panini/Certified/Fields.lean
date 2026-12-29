import Panini.Certified.CompoundGender
import Panini.Batch.B102

/-!
# From crop names to field names, and other affixes in 5.2

We follow the [Kāśikā, Puṣpā transcription](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/)
with numbers from the pinned text. The query concerns an actual
taddhita proposal on semantically connected input. Its answer includes
the technical suffix with markers on the selected base, preserving
any special shape prescribed at this step. A fixed form, when the
rule prescribes one, is distinguished from an affix selection.
Ordinary treatment of markers, accent, junction, length and agreement
belongs to subsequent steps. The unsuffixed paraphrase is external.

## The four rules for fields

The grain class is not a finite sample. A query about any particular
grain has a headword and a crop referent. It is distinct from a generic
use of the word for grain, or an unrelated homonym. A field must be
where this crop originates, as opposed to a place where the crop is
stored. The lexical exceptions inspect the whole designation. We take
the long final of bhaṅgā in the Puṣpā reading of 4.

Rule 1 takes account of the exceptions at 2 and 3. Rule 4 gives
both alternatives, including the surviving khañ proposal of 1.
-/
namespace Panini.Certified.Fields

open Batch.B102 (Case)
open CompoundGender (Query check check_iff)

inductive Product where
  | affix (head suffix : String)
  | fixed (stem : String)
  deriving DecidableEq

inductive Crop where
  | particular (name : String) (id : Nat)
  | generic
  | other (name : String)

inductive Land where
  | field (grown : List Nat)
  | granary (contents : List Nat)
  | other

structure Farm where
  crop : Crop
  site : Land
  role : Case := .gen

def grown (q : Farm) : Option String :=
  match q.role,q.crop,q.site with
  | .gen,.particular name i,.field xs => if xs.contains i then some name else none
  | _,_,_ => none

def Plantation (q : Farm) (name : String) :=
  q.role = .gen ∧ ∃ i xs, q.crop = .particular name i ∧ q.site = .field xs ∧ i ∈ xs

theorem grown_iff (q : Farm) (name : String) : grown q = some name ↔ Plantation q name := by
  rcases q with ⟨c,d,r⟩
  cases r <;> cases c <;> cases d <;> simp [grown,Plantation]
  simp [and_assoc,and_comm,and_left_comm]

def rice := Batch.B102.rice
def barley := Batch.B102.obligatoryYat
def seeds := ["tila","māṣa","umā","bhaṅgā","aṇu"]

def fieldPlan (test : String → Bool) (suffixes : List String) (site : Farm) : List Product :=
  (grown site).toList.flatMap fun name =>
    if test name then suffixes.map (Product.affix name) else []

def FieldAnswer (base : String → Prop) (mark : String → Prop) (q : Query Farm Product) :=
  ∃ name suffix, Plantation q.site name ∧ base name ∧ mark suffix ∧ q.out = .affix name suffix

private theorem plan_iff (test : String → Bool) (suffixes : List String)
    (base mark : String → Prop) (hb : ∀ x, test x = true ↔ base x)
    (hm : ∀ y, y ∈ suffixes ↔ mark y) (q : Query Farm Product) :
    check (fieldPlan test suffixes) q = true ↔ FieldAnswer base mark q := by
  rw [check_iff]
  simp only [fieldPlan,FieldAnswer,List.mem_flatMap,Option.mem_toList,Option.mem_def,grown_iff]
  constructor
  · rintro ⟨name,hg,h⟩
    split at h
    · rename_i ht
      obtain ⟨suffix,hs,r⟩ := List.mem_map.mp h
      exact ⟨name,suffix,hg,(hb name).mp ht,(hm suffix).mp hs,r.symm⟩
    · contradiction
  · rintro ⟨name,suffix,hg,ht,hs,r⟩
    refine ⟨name,hg,?_⟩
    rw [if_pos ((hb name).mpr ht)]
    exact List.mem_map.mpr ⟨suffix,(hm suffix).mpr hs,r.symm⟩

private def farm (n a : String) (cropId := 4) : Query Farm Product :=
  ⟨⟨.particular n cropId,.field [3,4],.gen⟩,.affix n a⟩

def Rice (x : String) := x = "vrīhi" ∨ x = "śāli"
def Barley (x : String) := x = "yava" ∨ x = "yavaka" ∨ x = "ṣaṣṭika"
def Seed (x : String) :=
  x = "tila" ∨ x = "māṣa" ∨ x = "umā" ∨ x = "bhaṅgā" ∨ x = "aṇu"

def ordinary (x : String) := !(rice ++ barley).contains x

-- coverage: 5.2.1 | exactField | Add khañ for the growing field of any particular grain in the genitive unless a mandatory exception takes over.
-- reading: 5.2.1 | exactField | Kāśikā on the plural excluding the generic word and bhavana as origin. Mandatory 2 and 3 displace khañ, while 4 retains it. | Lexical designation and referent, genitive relation, land type, crops produced there and marked output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.1.htm
theorem exactField : RuleExact "5.2.1" (check (fieldPlan ordinary ["khañ"]))
    (FieldAnswer (fun x => ¬ Rice x ∧ ¬ Barley x) (· = "khañ")) := by
  refine ⟨plan_iff _ _ _ _ ?_ ?_,⟨farm "mudga" "khañ",rfl⟩,⟨farm "mudga" "khañ" 8,rfl⟩⟩
  · intro x
    simp [ordinary,rice,barley,Batch.B102.rice,Batch.B102.obligatoryYat,Rice,Barley,
      List.contains_iff_mem,and_assoc]
  · intro y; simp

-- coverage: 5.2.2 | exactRice | Replace the field-name default with ḍhak for vrīhi and śāli.
-- reading: 5.2.2 | exactRice | Kāśikā mandatory exception to 1 carrying the field of production. | Crop headword and referent, case, field and its produce, proposed marked affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.2.htm
theorem exactRice : RuleExact "5.2.2" (check (fieldPlan rice.contains ["ḍhak"]))
    (FieldAnswer Rice (· = "ḍhak")) := by
  refine ⟨plan_iff _ _ _ _ ?_ ?_,⟨farm "śāli" "ḍhak",rfl⟩,⟨farm "śāli" "khañ",rfl⟩⟩
  · intro x; simp [rice,Batch.B102.rice,Rice]
  · intro y; simp

-- coverage: 5.2.3 | exactBarley | Add yat for the growing field of yava, yavaka or ṣaṣṭika.
-- reading: 5.2.3 | exactBarley | Kāśikā second mandatory exception to khañ with the same genitive and location. | Crop headword and referent, case, field and its produce, proposed marked affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.3.htm
theorem exactBarley : RuleExact "5.2.3" (check (fieldPlan barley.contains ["yat"]))
    (FieldAnswer Barley (· = "yat")) := by
  refine ⟨plan_iff _ _ _ _ ?_ ?_,⟨farm "yavaka" "yat",rfl⟩,⟨farm "yava" "khañ",rfl⟩⟩
  · intro x; simp [barley,Batch.B102.obligatoryYat,Barley]
  · intro y; simp

-- coverage: 5.2.4 | exactSeeds | Offer yat alongside khañ for the five named crops, including umā and bhaṅgā.
-- reading: 5.2.4 | exactSeeds | Puṣpā Kāśikā on optional yat, taking these species as grains in the field reading. | Crop headword and referent, case, field and its produce, proposed marked affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSeeds : RuleExact "5.2.4" (check (fieldPlan seeds.contains ["yat","khañ"]))
    (FieldAnswer Seed (fun x => x = "yat" ∨ x = "khañ")) := by
  refine ⟨plan_iff _ _ _ _ ?_ ?_,⟨farm "aṇu" "khañ",rfl⟩,⟨farm "yava" "yat",rfl⟩⟩
  · intro x; simp [seeds,Seed]
  · intro y; simp

/-!
## Compounds and their readings

The base is a list of citation forms of the constituent words. An output
can consist of that very base plus the marked suffix. When an irregular
shape is required the output gives the stipulated base instead. An atomic
input such as ayānaya is a lexeme in its indicated sense. The case is
that of the relation in the paraphrase, not the visible ending after
composition. In particular at 6 we keep the genitive analysis of the
Kāśikā even for the indeclinable compound.
-/

inductive Image where | likeness | entireFace | facing | other
  deriving DecidableEq
inductive Foot where | extent | likeness | other
  deriving DecidableEq
inductive Time where | future | nonfuture
  deriving DecidableEq
inductive Travel where | shore | intensity | asDesired | other
  deriving DecidableEq

inductive Limit where | forefoot | wholeFoot | other
  deriving DecidableEq

/-- A board viewed from the moving side. A record describes one
occupied square with its piece and any companions. Enemy entries
are the legal destinations of opposing pieces at this move. -/
structure Square where
  position : Nat
  companions : List Nat
  deriving DecidableEq

structure Play where
  clockwise : Bool
  enemyClockwise : Bool
  boardHead : Nat
  square : Square
  others : List Square
  enemyDestinations : List Nat
  deriving DecidableEq

def defended (b : Play) :=
  b.clockwise && !b.enemyClockwise && b.square.position == b.boardHead &&
  (b.square :: b.others).all (fun x =>
    !x.companions.isEmpty && !b.enemyDestinations.contains x.position)

def Defended (b : Play) :=
  b.clockwise = true ∧ b.enemyClockwise = false ∧ b.square.position = b.boardHead ∧
  ∀ x ∈ b.square :: b.others, x.companions ≠ [] ∧ x.position ∉ b.enemyDestinations

theorem defended_iff (b : Play) : defended b = true ↔ Defended b := by
  simp [defended,Defended,List.all_eq_true,and_assoc]

inductive Meaning where
  | made (entireObject : Bool)
  | reflection (kind : Image)
  | pervades
  | reaches (limit : Limit)
  | fastened (measure : Foot)
  | eating | boardMove (play : Play)
  | experiences
  | journey (time : Time) (way : Travel)
  | unrelated
  deriving DecidableEq

structure Expression where
  base : List String
  role : Case
  meaning : Meaning

abbrev Attachment := List String × String
abbrev Test := Query Expression Attachment

def grant (test : Bool) (bases : List String) (marks : List String) : List Attachment :=
  if test then marks.map (fun a => (bases,a)) else []

theorem grant_iff (test : Bool) (base : List String) (marks : List String) (a : Attachment) :
    a ∈ grant test base marks ↔ test = true ∧ a.1 = base ∧ a.2 ∈ marks := by
  cases a
  cases test <;> simp [grant,and_assoc,and_left_comm,and_comm]
  exact fun _ => eq_comm

def leather (e : Expression) :=
  grant (e.base == ["sarva","carman"] && e.role == .inst && e.meaning == .made true)
    e.base ["kha","khañ"]

def Leather (q : Test) :=
  q.site.meaning = .made true ∧ q.site.role = .inst ∧ q.site.base = ["sarva","carman"] ∧
    (q.out = (q.site.base,"kha") ∨ q.out = (q.site.base,"khañ"))

private def sample (xs : List String) (m : Meaning) (c := Case.acc) (a := "kha") : Test :=
  ⟨⟨xs,c,m⟩,(xs,a)⟩

-- coverage: 5.2.5 | exactLeather | Attach kha or khañ to sarva-carman in an instrumental construction where the product is made entirely of leather.
-- reading: 5.2.5 | exactLeather | Kāśikā asamartha compound. Sarva scopes over what is made, excluding the reading where a whole hide is the material. | Original members, role, scope in the manufacturing description, recombined base and proposed technical suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.5.htm
theorem exactLeather : RuleExact "5.2.5" (check leather) Leather := by
  refine ⟨?_,⟨sample ["sarva","carman"] (.made true) .inst,rfl⟩,
    ⟨sample ["sarva","carman"] (.made false) .inst,rfl⟩⟩
  rintro ⟨e,x,y⟩
  simp [check_iff,leather,grant_iff,Leather,and_or_left,and_assoc,and_comm,and_left_comm]

/-- The exceptional compounds of 6 distinguish sama 'all' from
the preverb sam. Both also require a seat of the reflected image. -/
def mirror (e : Expression) : List Attachment :=
  if e.role == .gen then
    match e.meaning with
    | .reflection .likeness => grant (e.base == ["yathā","mukha"]) ["yathāmukha"] ["kha"]
    | .reflection .entireFace => grant (e.base == ["sama","mukha"]) ["saṃmukha"] ["kha"]
    | _ => []
  else []

def Mirror (q : Test) :=
  q.site.role = .gen ∧
    ((q.site.base = ["yathā","mukha"] ∧ q.site.meaning = .reflection .likeness ∧
      q.out = (["yathāmukha"],"kha")) ∨
     (q.site.base = ["sama","mukha"] ∧ q.site.meaning = .reflection .entireFace ∧
      q.out = (["saṃmukha"],"kha")))

-- coverage: 5.2.6 | exactMirror | Give kha on yathāmukha for a likeness or saṃmukha for the entire face when naming the reflecting medium.
-- reading: 5.2.6 | exactMirror | Kāśikā genitive relation and Bālamanoramā on the special compound from sama in the sense of sarva, excluding the prefix sam. | Constituents, relation in the paraphrase and analysis of the image reflected, proposed exceptional base and affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.6.htm
theorem exactMirror : RuleExact "5.2.6" (check mirror) Mirror := by
  refine ⟨?_,⟨⟨⟨["sama","mukha"],.gen,.reflection .entireFace⟩,(["saṃmukha"],"kha")⟩,rfl⟩,
    ⟨⟨⟨["sam","mukha"],.gen,.reflection .facing⟩,(["saṃmukha"],"kha")⟩,rfl⟩⟩
  rintro ⟨⟨xs,c,m⟩,x,y⟩
  by_cases h : c = .gen
  · cases m with
    | reflection i => cases i <;> simp [check_iff,mirror,Mirror,h,grant_iff,and_assoc]
    | _ => simp [check_iff,mirror,Mirror,h]
  · simp [check_iff,mirror,Mirror,h]

def spread (e : Expression) :=
  grant (e.role == .acc && e.meaning == .pervades &&
    e.base.head? == some "sarva" &&
    e.base.getLast?.any ["pathin","aṅga","karman","patra","pātra"].contains)
    e.base ["kha"]

def Spread (q : Test) :=
  q.site.role = .acc ∧ q.site.meaning = .pervades ∧
  (∃ xs, q.site.base = "sarva" :: xs) ∧
  (∃ init z, q.site.base = init ++ [z] ∧
    (z = "pathin" ∨ z = "aṅga" ∨ z = "karman" ∨ z = "patra" ∨ z = "pātra")) ∧
  q.out = (q.site.base,"kha")

private theorem last_iff (xs words : List String) :
    xs.getLast?.any words.contains = true ↔
      ∃ init z, xs = init ++ [z] ∧ z ∈ words := by
  cases h : xs.getLast? with
  | none =>
    have he : xs = [] := by simpa using h
    simp [he]
  | some z =>
    simp only [Option.any_some,List.contains_iff_mem]
    constructor
    · exact fun hz => ⟨_, z, (List.getLast?_eq_some_iff.mp h).choose_spec, hz⟩
    · rintro ⟨ys,w,hx,hw⟩
      have hw' := List.getLast?_eq_some_iff.mpr (show ∃ as, xs = as ++ [w] from ⟨ys,hx⟩)
      rw [h] at hw'
      exact (Option.some.inj hw').symm ▸ hw

-- coverage: 5.2.7 | exactSpread | Add kha to an accusative object of pervasion starting with sarva and ending with one of the five listed members.
-- reading: 5.2.7 | exactSpread | Kāśikā reading sarvādi and the five final members as separate constraints on the prātipadika. | Ordered original member identities including pathin before its regular compound change, case, relation and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.7.htm
theorem exactSpread : RuleExact "5.2.7" (check spread) Spread := by
  refine ⟨?_,⟨sample ["sarva","pātra"] .pervades,rfl⟩,
    ⟨sample ["sarva","patra","anna"] .pervades,rfl⟩⟩
  rintro ⟨e,x,y⟩
  simp [check_iff,spread,grant_iff,Spread,List.head?_eq_some_iff,last_iff,and_assoc]

def foot (e : Expression) :=
  grant (e.role == .acc && e.meaning == .reaches .forefoot &&
    e.base == ["āṅ","prapada"]) e.base ["kha"]

def FootLimit (q : Test) :=
  q.site.role = .acc ∧ q.site.meaning = .reaches .forefoot ∧
    q.site.base = ["āṅ","prapada"] ∧ q.out = (q.site.base,"kha")

-- coverage: 5.2.8 | exactFoot | Add kha when reaching as far as the forepart of the foot, retaining the accusative analysis.
-- reading: 5.2.8 | exactFoot | Kāśikā on āṅ as a boundary in the avyayībhāva. A garment may be measured without being worn. | Compound members, case, reaching relation and endpoint in the paraphrase and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.8.htm
theorem exactFoot : RuleExact "5.2.8" (check foot) FootLimit := by
  refine ⟨?_,⟨sample ["āṅ","prapada"] (.reaches .forefoot),rfl⟩,
    ⟨sample ["āṅ","prapada"] (.reaches .wholeFoot),rfl⟩⟩
  rintro ⟨e,x,y⟩
  simp [check_iff,foot,grant_iff,FootLimit,and_assoc]

/-- At 9 each relation has a different accusative support. In the
board-game reading we use the Nyāsa's first explanation. The
piece is at the head of the board. Opposite movement alone is
insufficient. With companions present, the occupied spaces cannot
be entered by opposing pieces. The legality of individual opponent
moves belongs to the game rules, supplied in the board record. -/
def paired (e : Expression) :=
  if e.role == .acc then
    match e.meaning with
    | .fastened f => grant (f != .other && e.base == ["anu","pada"]) e.base ["kha"]
    | .eating => grant (e.base == ["sarva","anna"]) e.base ["kha"]
    | .boardMove b => grant (e.base == ["ayānaya"] && defended b) e.base ["kha"]
    | _ => []
  else []

def Paired (q : Test) :=
  q.site.role = .acc ∧
  ((q.site.base = ["anu","pada"] ∧
    (q.site.meaning = .fastened .extent ∨ q.site.meaning = .fastened .likeness)) ∨
   (q.site.base = ["sarva","anna"] ∧ q.site.meaning = .eating) ∨
   (q.site.base = ["ayānaya"] ∧ (∃ b, q.site.meaning = .boardMove b ∧ Defended b))) ∧
  q.out = (q.site.base,"kha")

-- coverage: 5.2.9 | exactPairs | Attach kha in the three ordered pairs for fitting the foot, eating all food or moving a game piece.
-- reading: 5.2.9 | exactPairs | Kāśikā ordered pairs with both senses of anu and Nyāsa on the piece already at the board head, opposed directions and protected positions. | Parsed terms, case, relation, board position, companions, possible enemy moves, directions and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.9.htm
theorem exactPairs : RuleExact "5.2.9" (check paired) Paired := by
  refine ⟨?_,⟨sample ["anu","pada"] (.fastened .likeness),rfl⟩,
    ⟨sample ["sarva","anna"] (.boardMove ⟨true,false,0,⟨0,[1]⟩,[],[4]⟩),rfl⟩⟩
  rintro ⟨⟨xs,c,m⟩,x,y⟩
  by_cases h : c = .acc
  · cases m with
    | boardMove b => simp [check_iff,paired,Paired,h,grant_iff,defended_iff,and_assoc]
    | fastened f => cases f <;> simp [check_iff,paired,Paired,h,grant_iff,and_assoc]
    | _ => simp [check_iff,paired,Paired,h,grant_iff,and_assoc]
  · simp [check_iff,paired,Paired,h]

private def piece (n : Nat) (moves escorts : List Nat) :=
  sample ["ayānaya"] (.boardMove ⟨true,false,1,⟨n,escorts⟩,[⟨5,[2]⟩],moves⟩)

theorem boardControls :
    check paired (piece 1 [3] [4]) = true ∧
    check paired (piece 1 [1] [4]) = false ∧
    check paired (piece 1 [5] [4]) = false ∧
    check paired (piece 1 [3] []) = false ∧
    check paired (piece 3 [2] [4]) = false := by decide

def experience (e : Expression) : List Attachment :=
  if e.role == .acc && e.meaning == .experiences then
    if e.base == ["para","avara"] then [(["parovara"],"kha")]
    else if e.base == ["para","paratara"] then [(["parampara"],"kha")]
    else grant (e.base == ["putra","pautra"]) e.base ["kha"]
  else []

def Experience (q : Test) :=
  q.site.role = .acc ∧ q.site.meaning = .experiences ∧ q.out.2 = "kha" ∧
  ((q.site.base = ["para","avara"] ∧ q.out.1 = ["parovara"]) ∨
   (q.site.base = ["para","paratara"] ∧ q.out.1 = ["parampara"]) ∨
   (q.site.base = ["putra","pautra"] ∧ q.out.1 = ["putra","pautra"]))

-- coverage: 5.2.10 | exactExperience | Select kha with the two exceptional bases parovara and parampara or the pair putra-pautra as object of experience.
-- reading: 5.2.10 | exactExperience | Kāśikā on both stipulations at suffixation. The independent homonym parampara does not supply these two constituents. | Two source words and their accusative relation to anubhava, changed or retained base and proposed suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.10.htm
theorem exactExperience : RuleExact "5.2.10" (check experience) Experience := by
  refine ⟨?_,⟨⟨⟨["para","paratara"],.acc,.experiences⟩,(["parampara"],"kha")⟩,rfl⟩,
    ⟨sample ["para","paratara"] .experiences,rfl⟩⟩
  rintro ⟨e,x,y⟩
  simp only [check_iff,experience,Experience,Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i h
    simp only [h.1,h.2,true_and]
    split
    · rename_i h₁; simp [h₁,and_comm]
    split
    · rename_i h₂; simp [h₂,and_comm]
    rename_i h₁ h₂
    by_cases h₃ : e.base = ["putra","pautra"] <;>
      simp [grant_iff,h₁,h₂,h₃,and_comm]
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun hx => h ⟨hx.1,hx.2.1⟩

def journey (e : Expression) : List Attachment :=
  let travel :=
    match e.meaning with
    | .journey .future .shore =>
      [["avāra","pāra"],["pāra","avāra"],["avāra"],["pāra"]].contains e.base
    | .journey .future .intensity => e.base == ["atyanta"]
    | .journey .future .asDesired => e.base == ["anu","kāma"]
    | _ => false
  grant (e.role == .acc && travel) e.base ["kha"]

def Journey (q : Test) :=
  q.site.role = .acc ∧
  ((q.site.meaning = .journey .future .shore ∧
    (q.site.base = ["avāra","pāra"] ∨ q.site.base = ["pāra","avāra"] ∨
     q.site.base = ["avāra"] ∨ q.site.base = ["pāra"])) ∨
   (q.site.meaning = .journey .future .intensity ∧ q.site.base = ["atyanta"]) ∨
   (q.site.meaning = .journey .future .asDesired ∧ q.site.base = ["anu","kāma"])) ∧
  q.out = (q.site.base,"kha")

-- coverage: 5.2.11 | exactJourney | Add kha to the accusative support of future movement, including either shore, both orders together, intensity and going at will.
-- reading: 5.2.11 | exactJourney | Kāśikā future gāmī, including both its expansions of avārapāra and its adverbial readings of atyanta and anukāma. | Original base members, paraphrase case, time and kind of motion, proposed affix on the same base. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactJourney : RuleExact "5.2.11" (check journey) Journey := by
  refine ⟨?_,⟨sample ["pāra"] (.journey .future .shore),rfl⟩,
    ⟨sample ["pāra"] (.journey .nonfuture .shore),rfl⟩⟩
  rintro ⟨⟨xs,c,m⟩,x,y⟩
  cases m with
  | journey t w => cases t <;> cases w <;> simp [check_iff,journey,Journey,grant_iff,and_assoc]
  | _ => simp [check_iff,journey,Journey,grant_iff]

/-! ## Two expressions for pregnancy and the hiring agreement

For 12 we adopt the first, accusative analysis in the Kāśikā. The
initial word keeps its ending. The second loses its ending as usual.
The alternative locative derivation refers to delivery each year.
At 13 we follow the reading with actual inheritance of vijāyate,
where the birth itself is near. The broader use about any imminent
event belongs to the other reading.
-/
inductive Episode where
  | gestation (throughout : Bool)
  | birth (imminent : Bool)
  | other

structure Calendar where
  terms : List String
  role : Case
  distributed : Bool
  event : Episode

def yearly (c : Calendar) : List Product :=
  match c.event with
  | .gestation whole =>
    if whole && c.distributed && c.terms == ["samā","samā"] && c.role == .acc then
      [.affix ("samā" ++ "ṃ" ++ "samā") "kha"]
    else []
  | _ => []

def Yearly (q : Query Calendar Product) :=
  q.site.event = .gestation true ∧ q.site.distributed = true ∧
  q.site.terms = ["samā","samā"] ∧ q.site.role = .acc ∧
  q.out = .affix "samāṃsamā" "kha"

-- coverage: 5.2.12 | exactYear | For carrying young throughout each year keep the first accusative in the distributive pair and attach kha.
-- reading: 5.2.12 | exactYear | Kāśikā first reading with vīpsā, accusative of duration and aluk of the first ending. | Repeated singular terms before inflection, case, distributive sense, extent of pregnancy and proposed base with suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.12.htm
theorem exactYear : RuleExact "5.2.12" (check yearly) Yearly := by
  let site : Calendar := ⟨["samā","samā"],.acc,true,.gestation true⟩
  refine ⟨?_,⟨⟨site,.affix "samāṃsamā" "kha"⟩,rfl⟩,
    ⟨⟨site,.affix "samāsamā" "kha"⟩,rfl⟩⟩
  intro q
  have hj : "samā" ++ "ṃ" ++ "samā" = "samāṃsamā" := rfl
  cases h : q.site.event <;>
    simp [check_iff,yearly,Yearly,h,hj,List.mem_ite_nil_right,and_assoc]

structure Near where
  today : String
  tomorrow : String
  alternatives : Bool
  event : Episode

def imminent (x : Near) : List Product :=
  match x.event with
  | .birth soon =>
    if soon && x.alternatives && [x.today,x.tomorrow] == ["adya","śvas"]
    then [.fixed "adyaśvīna"] else []
  | _ => []

def Imminent (q : Query Near Product) :=
  q.site.event = .birth true ∧ q.site.alternatives = true ∧
  q.site.today = "adya" ∧ q.site.tomorrow = "śvas" ∧ q.out = .fixed "adyaśvīna"

-- coverage: 5.2.13 | exactImminent | License the fixed stem adyaśvīna of one about to give birth today or tomorrow.
-- reading: 5.2.13 | exactImminent | Kāśikā with vijāyate carried forward, before feminine inflection. Excludes the school's alternative extension to death or separation. | Two temporal lexemes in the paraphrase, disjunction, event, imminence and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.13.htm
theorem exactImminent : RuleExact "5.2.13" (check imminent) Imminent := by
  refine ⟨?_,⟨⟨⟨"adya","śvas",true,.birth true⟩,.fixed "adyaśvīna"⟩,rfl⟩,
    ⟨⟨⟨"adya","śvas",true,.other⟩,.fixed "adyaśvīna"⟩,rfl⟩⟩
  intro q
  cases h : q.site.event <;>
    simp [check_iff,imminent,Imminent,h,List.mem_ite_nil_right,and_assoc]

/-- The agreement supplies the animal with which the person is
engaged and the event delimiting the work. Coincident dates of
unrelated events do not make them the same terminus. -/
inductive Terminus where
  | returnOf (animal : Nat)
  | other
  deriving DecidableEq

structure Worker where
  animal : String
  animalId : Nat
  particle : String
  paid : Bool
  stopEvent : Terminus

def hired (w : Worker) : List Product :=
  if w.paid && w.particle == "āṅ" && w.animal == "go" &&
      w.stopEvent == .returnOf w.animalId then [.fixed "āgavīna"]
  else []

def Hired (q : Query Worker Product) :=
  q.site.paid = true ∧ q.site.particle = "āṅ" ∧ q.site.animal = "go" ∧
  (∃ i, q.site.stopEvent = .returnOf i ∧ q.site.animalId = i) ∧
  q.out = .fixed "āgavīna"

-- coverage: 5.2.14 | exactHiring | Stipulate āgavīna for a hired worker whose contract lasts until the return of that same cow.
-- reading: 5.2.14 | exactHiring | Kāśikā on the āṅ and go basis and the same animal's return, fixed result of kha. | Hiring status, animal lexeme with individual identity, preceding particle, endpoint of the job and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.14.htm
theorem exactHiring : RuleExact "5.2.14" (check hired) Hired := by
  refine ⟨?_,⟨⟨⟨"go",4,"āṅ",true,.returnOf 4⟩,.fixed "āgavīna"⟩,rfl⟩,
    ⟨⟨⟨"go",4,"āṅ",true,.returnOf 9⟩,.fixed "āgavīna"⟩,rfl⟩⟩
  intro q
  simp [check_iff,hired,Hired,List.mem_ite_nil_right,and_assoc]

/-! ## Movement at 15–17

The compound anugu is already analyzed as following a cow. Adequacy
qualifies the movement. The target direction for abhyamitra is toward
the adversary. The stored terms are lexical entries in these senses.
The case at 15 follows Haradatta as reported by the Bālamanoramā.
-/
inductive Route where | following | road | toward | other
  deriving DecidableEq

structure TravelSite where
  stem : String
  route : Route
  role : Case
  adequate : Bool

def move (stem : String) (r : Route) (choices : List String) (t : TravelSite) :=
  if t.role == .acc && t.adequate && t.stem == stem && t.route == r
  then choices.map (Product.affix t.stem)
  else []

def Motion (q : Query TravelSite Product) (basis : String) (r : Route) :=
  q.site.role = .acc ∧ q.site.adequate = true ∧ q.site.stem = basis ∧ q.site.route = r

theorem move_iff (stem : String) (r : Route) (choices : List String) (q : Query TravelSite Product) :
    check (move stem r choices) q = true ↔
    Motion q stem r ∧ ∃ a ∈ choices, q.out = .affix stem a := by
  simp only [check_iff,move,Bool.and_eq_true,beq_iff_eq,Motion]
  split
  · rename_i h
    rcases h with ⟨⟨⟨hc,ha⟩,hs⟩,hr⟩
    simp [hc,ha,hs,hr,eq_comm]
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun hh => h ⟨⟨⟨hh.1.1,hh.1.2.1⟩,hh.1.2.2.1⟩,hh.1.2.2.2⟩

private def route (n : String) (r : Route) (a : String) (c := Case.acc) :
    Query TravelSite Product := ⟨⟨n,r,c,true⟩,.affix n a⟩

-- coverage: 5.2.15 | exactCow | Add kha to accusative anugu for sufficient movement after a cow.
-- reading: 5.2.15 | exactCow | Kāśikā with Haradatta's accusative of manner, on the already shortened compound from anu and go. | Compound identity, direction, case, adequacy of motion and marked answer. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.15.htm
theorem exactCow : RuleExact "5.2.15" (check (move "anugu" .following ["kha"]))
    (fun q => Motion q "anugu" .following ∧ q.out = .affix "anugu" "kha") := by
  refine ⟨?_,⟨route "anugu" .following "kha",rfl⟩,⟨route "anugu" .following "yat",rfl⟩⟩
  intro q
  simp [move_iff]

-- coverage: 5.2.16 | exactRoad | Both yat and kha are admitted with adhvan for sufficient travel.
-- reading: 5.2.16 | exactRoad | Kāśikā on accusative adhvan. The two separate stem preservation rules apply after affix selection. | Nominal identity, case, adequacy of travel and proposed marked output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.16.htm
theorem exactRoad : RuleExact "5.2.16" (check (move "adhvan" .road ["yat","kha"]))
    (fun q => Motion q "adhvan" .road ∧
      (q.out = .affix "adhvan" "yat" ∨ q.out = .affix "adhvan" "kha")) := by
  refine ⟨?_,⟨route "adhvan" .road "yat",rfl⟩,⟨route "adhvan" .road "kha" .gen,rfl⟩⟩
  intro q
  simp [move_iff]

-- coverage: 5.2.17 | exactEnemy | Add cha while retaining yat and kha for sufficient movement toward an enemy.
-- reading: 5.2.17 | exactEnemy | Kāśikā on ca carrying both affixes in addition to cha with accusative abhyamitra. | Compound identity, case, adequacy and direction of movement and proposed marked output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.17.htm
theorem exactEnemy : RuleExact "5.2.17" (check (move "abhyamitra" .toward ["cha","yat","kha"]))
    (fun q => Motion q "abhyamitra" .toward ∧
      (q.out = .affix "abhyamitra" "cha" ∨ q.out = .affix "abhyamitra" "yat" ∨
       q.out = .affix "abhyamitra" "kha")) := by
  refine ⟨?_,⟨route "abhyamitra" .toward "cha",rfl⟩,
    ⟨route "abhyamitra" .following "cha",rfl⟩⟩
  intro q
  simp [move_iff]

/-! ## Khañ in 18–23

A former cattle station is the *same land* as the place being named
now. A past association with a different place is insufficient. The
day measurement at 19 concerns a distance attainable in one day by a
horse. It does not require that someone actually rode that distance.
-/
structure Past where
  word : String
  place : Nat
  pensThen : List Nat
  pensNow : List Nat

def oldPen (x : Past) : List Product :=
  if x.word == "goṣṭha" && x.pensThen.contains x.place && !x.pensNow.contains x.place
  then [.affix x.word "khañ"] else []

def OldPen (q : Query Past Product) :=
  q.site.word = "goṣṭha" ∧ q.site.place ∈ q.site.pensThen ∧ q.site.place ∉ q.site.pensNow ∧
  q.out = .affix "goṣṭha" "khañ"

-- coverage: 5.2.18 | exactPen | Add khañ in the own sense of goṣṭha for land formerly serving as a cattle station and no longer doing so.
-- reading: 5.2.18 | exactPen | Kāśikā on bhūtapūrva modifying the location. The ongoing use is expressly excluded. | Word, individual land and its historical and current cattle-station records, proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.18.htm
theorem exactPen : RuleExact "5.2.18" (check oldPen) OldPen := by
  refine ⟨?_,⟨⟨⟨"goṣṭha",2,[1,2],[1]⟩,.affix "goṣṭha" "khañ"⟩,rfl⟩,
    ⟨⟨⟨"goṣṭha",2,[1,2],[2]⟩,.affix "goṣṭha" "khañ"⟩,rfl⟩⟩
  intro q
  by_cases h : q.site.word = "goṣṭha" <;>
    simp [check_iff,oldPen,OldPen,h,List.mem_ite_nil_right,and_assoc]

structure Distance where
  agent : String
  role : Case
  days : Nat
  measuresRoad : Bool

def rangeOf (x : Distance) : List Product :=
  if x.measuresRoad && x.role == .gen && x.days == 1 && x.agent == "aśva"
    then [.affix x.agent "khañ"] else []

def RangeOf (q : Query Distance Product) :=
  q.site.agent = "aśva" ∧ q.site.role = .gen ∧ q.site.days = 1 ∧
    q.site.measuresRoad = true ∧ q.out = .affix "aśva" "khañ"

-- coverage: 5.2.19 | exactDistance | The road distance of a horse's one-day journey takes khañ on aśva.
-- reading: 5.2.19 | exactDistance | Kāśikā genitive agent with the one-day value modifying the distance covered. | Agent lexical identity, case, kind of measure, days and proposed marked formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.19.htm
theorem exactDistance : RuleExact "5.2.19" (check rangeOf) RangeOf := by
  refine ⟨?_,⟨⟨⟨"aśva",.gen,1,true⟩,.affix "aśva" "khañ"⟩,rfl⟩,
    ⟨⟨⟨"aśva",.gen,2,true⟩,.affix "aśva" "khañ"⟩,rfl⟩⟩
  intro q
  by_cases h : q.site.agent = "aśva" <;>
    simp [check_iff,rangeOf,RangeOf,h,List.mem_ite_nil_right,and_assoc,and_comm,and_left_comm]

/-- For these stipulations distinguish the shortened or substituted
base, the prescribed suffix, and the conventional stem. -/
structure Stipulated where
  base : String
  affix : String
  stem : String
  deriving DecidableEq

inductive Value where | timid | improper | other
  deriving DecidableEq
structure Convention where
  members : List String
  caseOf : Case
  use : Value

def reduce (x : Convention) : List Stipulated :=
  if x.caseOf == .acc then
    match x.members with
    | [head,tail] =>
      if head == "śālā" && tail == "praveśana" && x.use == .timid then
        [⟨head,"khañ","śālīna"⟩]
      else if head == "kūpa" && tail == "avatāra" && x.use == .improper then
        [⟨head,"khañ","kaupīna"⟩]
      else []
    | _ => []
  else []

def Reduced (q : Query Convention Stipulated) :=
  q.site.caseOf = .acc ∧
    ((q.site.members = ["śālā","praveśana"] ∧ q.site.use = .timid ∧
      q.out = ⟨"śālā","khañ","śālīna"⟩) ∨
     (q.site.members = ["kūpa","avatāra"] ∧ q.site.use = .improper ∧
      q.out = ⟨"kūpa","khañ","kaupīna"⟩))

-- coverage: 5.2.20 | exactReduced | In the conventional timid and improper meanings drop the second member, give khañ and require śālīna and kaupīna respectively.
-- reading: 5.2.20 | exactReduced | Kāśikā illustrative arha derivations and Nyāsa on the two deletions. The gloss is conventional, without a requirement of actual entry or descent. | Original members of the accusative paraphrase, conventional sense and proposed three-part formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.20.htm
theorem exactReduced : RuleExact "5.2.20" (check reduce) Reduced := by
  refine ⟨?_,⟨⟨⟨["śālā","praveśana"],.acc,.timid⟩,⟨"śālā","khañ","śālīna"⟩⟩,rfl⟩,
    ⟨⟨⟨["kūpa","avatāra"],.acc,.timid⟩,⟨"kūpa","khañ","kaupīna"⟩⟩,rfl⟩⟩
  rintro ⟨⟨xs,c,v⟩,o⟩
  by_cases h : c = .acc
  · match xs with
    | [] | [_] | _ :: _ :: _ :: _ => simp [check_iff,reduce,Reduced,h]
    | [a,b] =>
      by_cases h₁ : a = "śālā" <;> by_cases h₂ : a = "kūpa" <;>
        simp_all [check_iff,reduce,Reduced,List.mem_ite_nil_right,and_assoc]
  · simp [check_iff,reduce,Reduced,h]

/-- The collective supplies members together with the attested
attributes of the group. A person earning a living through work
done by that group need not personally belong to it. -/
structure Company where
  word : String
  role : Case
  person : Nat
  members : List Nat
  mixedOrigins : Bool
  fixedOccupation : Bool
  livesByLabour : Bool
  earnsByGroupWork : Bool

def living (x : Company) : List Product :=
  if x.role == .inst && x.word == "vrāta" && x.mixedOrigins &&
      !x.fixedOccupation && x.livesByLabour && x.earnsByGroupWork &&
      x.members.contains x.person then [.affix x.word "khañ"] else []

def Living (q : Query Company Product) :=
  q.site.role = .inst ∧ q.site.word = "vrāta" ∧ q.site.mixedOrigins = true ∧
  q.site.fixedOccupation = false ∧ q.site.livesByLabour = true ∧
  q.site.earnsByGroupWork = true ∧ q.site.person ∈ q.site.members ∧
  q.out = .affix "vrāta" "khañ"

-- coverage: 5.2.21 | exactLabour | Attach khañ for a member who lives by the instrumental vrāta work, excluding an outsider living from the same work.
-- reading: 5.2.21 | exactLabour | Kāśikā on the mixed group with no fixed occupation living by bodily exertion and the restriction to its own members. | Word, case, kind of group, means of livelihood, person, membership list and proposed answer. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactLabour : RuleExact "5.2.21" (check living) Living := by
  let ex (i : Nat) : Query Company Product :=
    ⟨⟨"vrāta",.inst,i,[2,3],true,false,true,true⟩,.affix "vrāta" "khañ"⟩
  refine ⟨?_,⟨ex 2,rfl⟩,⟨ex 4,rfl⟩⟩
  intro q
  by_cases h : q.site.word = "vrāta" <;>
    simp [check_iff,living,Living,h,List.mem_ite_nil_right,and_assoc]

/-- The friendship may be the state or the conduct of friends. A
person called by this name bears the relationship by transference.
The steps are represented by their occurrences, not by their length. -/
inductive Friendship where
  | bond | conduct | bearer (byTransfer : Bool) | other
  deriving DecidableEq

structure CompanyOfFriends where
  stepWord : String
  steps : List Nat
  role : Case
  result : Friendship

def companion (x : CompanyOfFriends) : List Stipulated :=
  if x.role == .inst && x.stepWord == "pada" && x.steps.length == 7 &&
    [Friendship.bond,.conduct,.bearer true].contains x.result
  then [⟨"saptapada","khañ","sāptapadīna"⟩] else []

def Companion (q : Query CompanyOfFriends Stipulated) :=
  q.site.role = .inst ∧ q.site.stepWord = "pada" ∧ q.site.steps.length = 7 ∧
    (q.site.result = .bond ∨ q.site.result = .conduct ∨ q.site.result = .bearer true) ∧
    q.out = ⟨"saptapada","khañ","sāptapadīna"⟩

-- coverage: 5.2.22 | exactFriend | Give sāptapadīna with khañ for friendship reached by seven steps, including a transferred use for a friend.
-- reading: 5.2.22 | exactFriend | Kāśikā and Nyāsa on attainment, instrumental basis, state or action of friends and secondary predication of a person. | Word for step, step occurrences in the means of attainment, paraphrase case, denotation, base with affix and output stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.22.htm
theorem exactFriend : RuleExact "5.2.22" (check companion) Companion := by
  let ex (r : Friendship) : Query CompanyOfFriends Stipulated :=
    ⟨⟨"pada",List.range 7,.inst,r⟩,⟨"saptapada","khañ","sāptapadīna"⟩⟩
  refine ⟨?_,⟨ex (.bearer true),rfl⟩,⟨ex (.bearer false),rfl⟩⟩
  intro q
  simp [check_iff,companion,Companion,List.mem_ite_nil_right,and_assoc]

/-- The Puṣpā reading हियङ्ग्वादेशः is unpacked by Bālamanoramā
as the substitution of hiyaṅgu. The intervening steps include guṇa
of u, replacement by av, and vṛddhi of the first vowel. -/
inductive Dairy where | ghee | butter | buttermilk | other
  deriving DecidableEq

structure Milk where
  time : String
  source : String
  role : Case
  product : Dairy
  designation : Bool

def fromMilk (m : Milk) : List Stipulated :=
  if [m.time,m.source] == ["hyas","godoha"] && m.role == .gen &&
      m.product == .ghee && m.designation then
    [⟨"hiyaṅgu","khañ","haiyaṅgavīna"⟩] else []

def FromMilk (q : Query Milk Stipulated) :=
  q.site.time = "hyas" ∧ q.site.source = "godoha" ∧ q.site.role = .gen ∧
  q.site.product = .ghee ∧ q.site.designation = true ∧
  q.out = ⟨"hiyaṅgu","khañ","haiyaṅgavīna"⟩

-- coverage: 5.2.23 | exactGhee | Substitute hiyaṅgu for yesterday's cow-milking and add khañ in the conventional name haiyaṅgavīna for ghee.
-- reading: 5.2.23 | exactGhee | Kāśikā ghṛta reading with Bālamanoramā on hiyaṅgu before guṇa and av. Other dairy products and ordinary descriptions are excluded. | Temporal and milk-source lexemes, case, product of this milk, designation status and complete proposed formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.23.htm
theorem exactGhee : RuleExact "5.2.23" (check fromMilk) FromMilk := by
  let ex (k : Dairy) : Query Milk Stipulated :=
    ⟨⟨"hyas","godoha",.gen,k,true⟩,⟨"hiyaṅgu","khañ","haiyaṅgavīna"⟩⟩
  refine ⟨?_,⟨ex .ghee,rfl⟩,⟨ex .buttermilk,rfl⟩⟩
  intro q
  simp [check_iff,fromMilk,FromMilk,List.mem_ite_nil_right,and_assoc]

theorem rejectLaterBase :
    check fromMilk ⟨⟨"hyas","godoha",.gen,.ghee,true⟩,
      ⟨"hiyaṅgava","khañ","haiyaṅgavīna"⟩⟩ = false := by decide

/-! ## From fruits and body parts to instruments of fame

Both lists are those printed with 24 in the Puṣpā edition of the
Kāśikā. In particular the second includes makha and bhrūbhaṅga. The
input string is the lexical entry in the sense specified in the gaṇa.
25 inherits mūla alone, and 26 no longer inherits the genitive.
-/

inductive Term where
  | ripening | base | known | other
  deriving DecidableEq

structure Nominal where
  head : String
  role : Case
  sense : Term

def pilu := ["pīlu","karkandhu","śamī","karīra","kuvala","badara","aśvattha","khadira"]
def karna := ["karṇa","akṣi","nakha","mukha","makha","keśa","pāda","gulpha","bhrūbhaṅga",
  "danta","oṣṭha","pṛṣṭha","aṅguṣṭha"]

def FruitWord (x : String) :=
  x = "pīlu" ∨ x = "karkandhu" ∨ x = "śamī" ∨ x = "karīra" ∨ x = "kuvala" ∨
  x = "badara" ∨ x = "aśvattha" ∨ x = "khadira"

def BodyWord (x : String) :=
  x = "karṇa" ∨ x = "akṣi" ∨ x = "nakha" ∨ x = "mukha" ∨ x = "makha" ∨
  x = "keśa" ∨ x = "pāda" ∨ x = "gulpha" ∨ x = "bhrūbhaṅga" ∨ x = "danta" ∨
  x = "oṣṭha" ∨ x = "pṛṣṭha" ∨ x = "aṅguṣṭha"

def ripen (x : Nominal) : List Product :=
  if x.role == .gen then
    match x.sense with
    | .ripening => if pilu.contains x.head then [.affix x.head "kuṇap"] else []
    | .base => if karna.contains x.head then [.affix x.head "jāhac"] else []
    | _ => []
  else []

def Ripening (q : Query Nominal Product) :=
  q.site.role = .gen ∧
   ((q.site.sense = .ripening ∧ FruitWord q.site.head ∧ q.out = .affix q.site.head "kuṇap") ∨
    (q.site.sense = .base ∧ BodyWord q.site.head ∧ q.out = .affix q.site.head "jāhac"))

private def entry (b a : String) (k : Term) (c := Case.gen) : Query Nominal Product :=
  ⟨⟨b,c,k⟩,.affix b a⟩

-- coverage: 5.2.24 | exactRipening | Give kuṇap for ripening with the pīlu list and jāhac for the base with the karṇa list.
-- reading: 5.2.24 | exactRipening | Ordered correspondence between both gaṇas, two meanings and two affixes under the genitive. The lists follow the Kāśikā Puṣpā transcription. | Lexical name in its analyzed sense, relation, case, base and proposed technical suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactRipening : RuleExact "5.2.24" (check ripen) Ripening := by
  refine ⟨?_,⟨entry "aṅguṣṭha" "jāhac" .base,rfl⟩,⟨entry "pīlu" "jāhac" .base,rfl⟩⟩
  intro q
  by_cases hg : q.site.role = .gen
  · cases hs : q.site.sense <;>
      simp [check_iff,ripen,Ripening,hg,hs,pilu,karna,FruitWord,BodyWord,List.mem_ite_nil_right]
  · simp [check_iff,ripen,Ripening,hg]

def fortnight (x : Nominal) : List Product :=
  if x.role == .gen && x.head == "pakṣa" && x.sense == .base then [.affix x.head "ti"] else []

def FirstDay (q : Query Nominal Product) :=
  q.site.head = "pakṣa" ∧ q.site.role = .gen ∧ q.site.sense = .base ∧
  q.out = .affix "pakṣa" "ti"

-- coverage: 5.2.25 | exactFirstDay | Only the base or beginning sense of the pair carries over, with ti after genitive pakṣa.
-- reading: 5.2.25 | exactFirstDay | Kāśikā partial inheritance of mūla alone, as in the first day of a fortnight. | Lexeme, case and intended relation, including ripening as a control, proposed marked formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.25.htm
theorem exactFirstDay : RuleExact "5.2.25" (check fortnight) FirstDay := by
  refine ⟨?_,⟨entry "pakṣa" "ti" .base,rfl⟩,⟨entry "pakṣa" "ti" .ripening,rfl⟩⟩
  intro q
  by_cases h : q.site.head = "pakṣa" <;>
    simp [check_iff,fortnight,FirstDay,h,List.mem_ite_nil_right,and_assoc]

def fame (x : Nominal) : List Product :=
  if x.role == .inst && x.sense == .known then
    ["cuñcup","caṇap"].map (Product.affix x.head)
  else []

def Famous (q : Query Nominal Product) :=
  q.site.role = .inst ∧ q.site.sense = .known ∧
    (q.out = .affix q.site.head "cuñcup" ∨ q.out = .affix q.site.head "caṇap")

-- coverage: 5.2.26 | exactFame | Either cuñcup or caṇap is available with any nominal in the instrumental as the means by which one is known.
-- reading: 5.2.26 | exactFame | Kāśikā vitta in the sense of well known or recognized. No further lexical restriction on the instrumental support. | Nominal in a connected paraphrase, case, sense and proposed marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactFame : RuleExact "5.2.26" (check fame) Famous := by
  refine ⟨?_,⟨entry "vidyā" "cuñcup" .known .inst,rfl⟩,⟨entry "vidyā" "caṇap" .known,rfl⟩⟩
  intro q
  simp [check_iff,fame,Famous,List.mem_ite_nil_right,and_assoc]

/-! ## Meanings of particles and fixed names

In 27 the suffix carries the particle's own sense. Do not collapse
the two homophonous suffixes. At 28–30 follow the Kāśikā account of
a preverb denoting an action with its participant. We give the core
prescriptions before the additional vārttikas concerning pollen, etc.
-/
inductive Reading where
  | separate
  | action (participants : List Nat)
  | unrelated

structure Particle where
  word : String
  sense : Reading

def apart (p : Particle) : List Product :=
  match p.sense with
  | .separate =>
    if p.word == "vi" then [.affix p.word "nā"]
    else if p.word == "nañ" then [.affix p.word "nāñ"] else []
  | _ => []

def Apart (q : Query Particle Product) :=
  q.site.sense = .separate ∧
    ((q.site.word = "vi" ∧ q.out = .affix "vi" "nā") ∨
     (q.site.word = "nañ" ∧ q.out = .affix "nañ" "nāñ"))

-- coverage: 5.2.27 | exactApart | In the separative sense attach nā to vi and nāñ to nañ, keeping the marker that distinguishes them.
-- reading: 5.2.27 | exactApart | Kāśikā and Nyāsa reading na saha as a restriction on the bases, with the affixes in the respective base senses. | Lexical particle, its use and the proposed marked attachment before accent assignment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.27.htm
theorem exactApart : RuleExact "5.2.27" (check apart) Apart := by
  refine ⟨?_,⟨⟨⟨"nañ",.separate⟩,.affix "nañ" "nāñ"⟩,rfl⟩,
    ⟨⟨⟨"nañ",.separate⟩,.affix "nañ" "nā"⟩,rfl⟩⟩
  intro q
  cases hs : q.site.sense with
  | separate =>
    by_cases hv : q.site.word = "vi" <;> by_cases hn : q.site.word = "nañ" <;>
      simp_all [check_iff,apart,Apart]
  | _ => simp [check_iff,apart,Apart,hs]

def action (heads options : List String) (p : Particle) : List Product :=
  match p.sense with
  | .action xs =>
    if !xs.isEmpty && heads.contains p.word then options.map (Product.affix p.word) else []
  | _ => []

def WithParticipant (x : Particle) :=
  ∃ i is, x.sense = .action (i :: is)

theorem action_iff (heads options : List String) (q : Query Particle Product) :
    check (action heads options) q = true ↔
      WithParticipant q.site ∧ q.site.word ∈ heads ∧
      ∃ a ∈ options, q.out = .affix q.site.word a := by
  cases h : q.site.sense with
  | action xs =>
    cases xs <;> simp [WithParticipant,check_iff,action,h,List.mem_ite_nil_right]
    simp [eq_comm]
  | _ => simp [WithParticipant,check_iff,action,h]

private def pref (x m : String) : Query Particle Product :=
  ⟨⟨x,.action [1]⟩,.affix x m⟩

-- coverage: 5.2.28 | exactVi | Give śālac or śaṅkaṭac on vi used for an action together with a participant.
-- reading: 5.2.28 | exactVi | Kāśikā sasādhanakriyā derivation of the quality terms, prior to independent kaṭac at 29. | Preverb lexeme, denoted action and participants, proposed base and marked affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactVi : RuleExact "5.2.28" (check (action ["vi"] ["śālac","śaṅkaṭac"]))
    (fun q => WithParticipant q.site ∧ q.site.word = "vi" ∧
      (q.out = .affix "vi" "śālac" ∨ q.out = .affix "vi" "śaṅkaṭac")) := by
  refine ⟨?_,⟨pref "vi" "śālac",rfl⟩,⟨pref "vi" "kaṭac",rfl⟩⟩
  intro q
  by_cases h : q.site.word = "vi" <;> simp [action_iff,h]

-- coverage: 5.2.29 | exactKatac | Add kaṭac on sam, pra and ud, including vi by ca.
-- reading: 5.2.29 | exactKatac | Nyāsa on the inherited preverb sense and Kāśikā on ca. Separate vārttika extensions do not enter this grant. | Preverb lexeme, denoted action and participants, proposed marked attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.29.htm
theorem exactKatac : RuleExact "5.2.29" (check (action ["sam","pra","ud","vi"] ["kaṭac"]))
    (fun q => WithParticipant q.site ∧
      (q.site.word = "sam" ∨ q.site.word = "pra" ∨ q.site.word = "ud" ∨ q.site.word = "vi") ∧
      q.out = .affix q.site.word "kaṭac") := by
  refine ⟨?_,⟨pref "vi" "kaṭac",rfl⟩,⟨pref "ava" "kaṭac",rfl⟩⟩
  intro q
  simp [action_iff]

-- coverage: 5.2.30 | exactAva | Select kuṭārac on ava, with kaṭac retained from the previous rule.
-- reading: 5.2.30 | exactAva | Kāśikā on ca retaining kaṭac with the same action and participant condition as the preceding preverb prescriptions. | Lexical identity and denotation of the particle with proposed marked attachment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactAva : RuleExact "5.2.30" (check (action ["ava"] ["kuṭārac","kaṭac"]))
    (fun q => WithParticipant q.site ∧ q.site.word = "ava" ∧
      (q.out = .affix "ava" "kuṭārac" ∨ q.out = .affix "ava" "kaṭac")) := by
  refine ⟨?_,⟨pref "ava" "kaṭac",rfl⟩,⟨pref "ava" "śālac",rfl⟩⟩
  intro q
  by_cases h : q.site.word = "ava" <;> simp [action_iff,h]

/-!
## Names at 31–34

Direct naming is tested here. At 31 and 32 a bend can subsequently give
a name to the nose or its owner by association. In 32 the extension to
cloth or hair is by comparison. None of these secondary predications
introduces a new suffix on its own. At 33 take the two changes of ni
in order and keep the additional ka proposal of the Bhāṣya separate.
At 34 the designation is specifically a place on or near a mountain.
-/
inductive Part where | nose | other
  deriving DecidableEq

inductive Feature where
  | bend (ofPart : Part)
  | unrelated
  deriving DecidableEq

structure Curve where
  particle : String
  meaning : Feature
  asName : Bool

def shape (word : String) (options : List (String × String)) (x : Curve) : List Product :=
  if x.asName && x.meaning == .bend .nose && x.particle == word then
    options.map (fun a => .affix a.1 a.2)
  else []

def NasalBend (q : Query Curve Product) (word : String) :=
  q.site.asName = true ∧ q.site.meaning = .bend .nose ∧ q.site.particle = word

private theorem shape_iff (word : String) (options : List (String × String)) (q : Query Curve Product) :
    check (shape word options) q = true ↔
      NasalBend q word ∧ q.out ∈ options.map (fun a => Product.affix a.1 a.2) := by
  simp only [check_iff,shape,NasalBend,List.mem_ite_nil_right,Bool.and_eq_true,beq_iff_eq,and_assoc]

private def bent (base newStem mark : String) (name := true) : Query Curve Product :=
  ⟨⟨base,.bend .nose,name⟩,.affix newStem mark⟩

-- coverage: 5.2.31 | exactBendAva | Give ṭīṭac, nāṭac or bhraṭac after ava as a conventional designation of the bending of a nose.
-- reading: 5.2.31 | exactBendAva | Kāśikā with ava from 30 and nāsikā as the related body part, before transferred uses. | Particle, feature and body part, naming context and proposed marked formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.31.htm
theorem exactBendAva : RuleExact "5.2.31"
    (check (shape "ava" [("ava","ṭīṭac"),("ava","nāṭac"),("ava","bhraṭac")]))
    (fun q => NasalBend q "ava" ∧ (q.out = .affix "ava" "ṭīṭac" ∨
      q.out = .affix "ava" "nāṭac" ∨ q.out = .affix "ava" "bhraṭac")) := by
  refine ⟨?_,⟨bent "ava" "ava" "bhraṭac",rfl⟩,⟨bent "ava" "ava" "nāṭac" false,rfl⟩⟩
  intro q
  simp [shape_iff]

-- coverage: 5.2.32 | exactBendNi | Give biḍac or birīsac on ni under the same naming condition.
-- reading: 5.2.32 | exactBendNi | Puṣpā Kāśikā on the two suffixes, with nāsikā, nata and saṃjñā inherited. Secondary comparison does not introduce either affix. | Particle, feature and body part, naming context and proposed marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBendNi : RuleExact "5.2.32"
    (check (shape "ni" [("ni","biḍac"),("ni","birīsac")]))
    (fun q => NasalBend q "ni" ∧ (q.out = .affix "ni" "biḍac" ∨
      q.out = .affix "ni" "birīsac")) := by
  refine ⟨?_,⟨bent "ni" "ni" "birīsac",rfl⟩,⟨bent "ni" "ni" "piṭac",rfl⟩⟩
  intro q
  simp [shape_iff]

-- coverage: 5.2.33 | exactBendPairs | Pair the substitute cika with inac and ci with piṭac under the naming condition.
-- reading: 5.2.33 | exactBendPairs | Kāśikā ordered substitutions from ni in the ongoing designation context before the supplementary ka prescription. | Original ni or other particle, feature and body part, naming context, proposed replacement base and suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBendPairs : RuleExact "5.2.33"
    (check (shape "ni" (["cika","ci"].zip ["inac","piṭac"])))
    (fun q => NasalBend q "ni" ∧ (q.out = .affix "cika" "inac" ∨
      q.out = .affix "ci" "piṭac")) := by
  refine ⟨?_,⟨bent "ni" "ci" "piṭac",rfl⟩,⟨bent "ni" "cika" "piṭac",rfl⟩⟩
  intro q
  simp [shape_iff,List.zip]

inductive Ground where
  | mountain | other
  deriving DecidableEq
inductive Terrain where
  | near | above | other
  deriving DecidableEq

structure Height where
  reference : Ground
  location : Terrain
  word : String
  asName : Bool

def terrain (x : Height) : List Stipulated :=
  if x.reference == .mountain && x.asName then
    match x.location with
    | .near => if x.word == "upa" then [⟨x.word,"tyakan","upatyakā"⟩] else []
    | .above => if x.word == "adhi" then [⟨x.word,"tyakan","adhityakā"⟩] else []
    | .other => []
  else []

def TerrainName (q : Query Height Stipulated) :=
  q.site.reference = .mountain ∧ q.site.asName = true ∧
   ((q.site.location = .near ∧ q.site.word = "upa" ∧
      q.out = ⟨"upa","tyakan","upatyakā"⟩) ∨
    (q.site.location = .above ∧ q.site.word = "adhi" ∧
      q.out = ⟨"adhi","tyakan","adhityakā"⟩))

-- coverage: 5.2.34 | exactTerrain | With tyakan give upatyakā for land near a mountain and adhityakā for high ground on it.
-- reading: 5.2.34 | exactTerrain | Kāśikā on the fixed mountain reference of the two names and the preservation of a before kā. | Terrain, location relative to the reference, particle and designation status, proposed stem with suffix and feminine form. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.34.htm
theorem exactTerrain : RuleExact "5.2.34" (check terrain) TerrainName := by
  refine ⟨?_,⟨⟨⟨.mountain,.above,"adhi",true⟩,⟨"adhi","tyakan","adhityakā"⟩⟩,rfl⟩,
    ⟨⟨⟨.mountain,.near,"adhi",true⟩,⟨"adhi","tyakan","adhityakā"⟩⟩,rfl⟩⟩
  intro q
  by_cases hg : q.site.reference = .mountain ∧ q.site.asName = true
  · cases h : q.site.location with
    | near =>
      by_cases hw : q.site.word = "upa" <;>
        simp [check_iff,terrain,TerrainName,h,hg.1,hg.2,hw]
    | above =>
      by_cases hw : q.site.word = "adhi" <;>
        simp [check_iff,terrain,TerrainName,h,hg.1,hg.2,hw]
    | other => simp [check_iff,terrain,TerrainName,h,hg.1,hg.2]
  · simp only [check_iff,terrain,TerrainName,Bool.and_eq_true,beq_iff_eq,if_neg hg]
    exact iff_of_false (List.not_mem_nil) fun hh => hg ⟨hh.1,hh.2.1⟩

end Panini.Certified.Fields
