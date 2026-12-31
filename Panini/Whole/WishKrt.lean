import Panini.Certified.KrtFormation
import Panini.Certified.EndingChanges
import Panini.Certified.VrddhiBases
import Panini.Derivation.CraftNouns
import Panini.Derivation.Markers
import Panini.Whole.StriyaSurface

/-!
# Two readings of vun through the feminine ending

We ask which readings a record supports. An evaluation and a speaker's
wish can independently concern the same actor and occurrence. These give
two analyses, not interchangeable spellings within one reading. Mere
repetition does not establish skill. The wishes have already been
interpreted as blessings, and identifiers denote resolved occurrences.

* Kāśikā and Nyāsa on the three skill roots and the wish about an action,
  with the speaker condition of Tattvabodhinī
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.149.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.150.htm
* Nasal glide, grade and expansion as in CraftNouns
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* Direct ṭāp and the pre-k change
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
* **Interpretive choice.** Take the Kāśikā's additional āśiṣi veto
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.45.htm
  Nyāsa ties this to 3.1.150. Tattvabodhinī there gives jīvakā explicitly.
  The ordinary 7.3.44 step alone would give jīvikā and nandikā. Here
  we reuse only the primary formation of CraftNouns, then apply the
  supplement at the handoff, giving jīvakā, nandakā and also bhavakā
  as in Kāśikā. We make no claim about unrelated uses of jīvikā.

Scope is unprefixed pru, sṛ, lū, jīv, nand and bhū with female agents.
No upapada, secondary sense, rival special feminine source, accent or
external sandhi. The first three roots under the wish reading and
inflections beyond the cited examples are model predictions. We take
the nasal position on the residue as supplied in EndingChanges. We
reuse the four ordinary non-address slots at pause from StriyaSurface.
Internal root bodies use SLP1, the input lexical keys and outputs IAST.
-/

namespace Panini.Whole.WishKrt

open Batch Certified Derivation
open Striya (Slot)

inductive Root where
  | pru | sr | lu | jiv | nand | bhu
  deriving DecidableEq

def key : Root → String
  | .pru => "pru" | .sr => "sṛ" | .lu => "lū"
  | .jiv => "jīv" | .nand => "nand" | .bhu => "bhū"

inductive Reading where
  | skill | blessing
  deriving DecidableEq

structure Performance where
  actor : Nat
  act : Nat
  well : Bool

structure Input where
  root : Root
  role : KrtFormation.Role
  speaker : Nat
  actor : Nat
  act : Nat
  reports : List Performance
  wishes : List KrtFormation.Wish
  nasalAt : List Nat
  slot : Slot

def Skill (x : Input) :=
  (x.root = .pru ∨ x.root = .sr ∨ x.root = .lu) ∧
  ∃ p ∈ x.reports, p.actor = x.actor ∧ p.act = x.act ∧ p.well = true

def Wish (x : Input) :=
  ∃ w ∈ x.wishes, w.speaker = x.speaker ∧ w.actor = x.actor ∧ w.act = x.act

def Evidence (x : Input) : Reading → Prop
  | .skill => Skill x
  | .blessing => Wish x

def Eligible (x : Input) (r : Reading) :=
  x.role = .agent ∧ 0 ∈ x.nasalAt ∧ Evidence x r

def Domain (x : Input) :=
  x.role = .agent ∧ 0 ∈ x.nasalAt ∧ (Skill x ∨ Wish x)

def excellent (x : Input) :=
  x.reports.any fun p => p.actor == x.actor && p.act == x.act && p.well

def verb (x : Input) : KrtFormation.Input :=
  {key := key x.root, gender := .f, transitive := x.root == .lu,
   features := if excellent x then [.proficient] else []}

def proposal (x : Input) : KrtFormation.Query :=
  ⟨verb x,KrtFormation.assemble (verb x) x.role (Markers.spell (CraftNouns.citation .vun))⟩

def discourse (x : Input) : KrtFormation.Discourse :=
  ⟨proposal x,x.speaker,x.actor,x.act,x.wishes⟩

def admits (x : Input) : Reading → Bool
  | .skill => KrtFormation.run KrtFormation.skilled (proposal x)
  | .blessing => KrtFormation.bless (discourse x)

theorem admits_iff (x : Input) (r : Reading) :
    admits x r = true ↔ x.role = .agent ∧ Evidence x r := by
  have parse : KrtFormation.Parses (proposal x) .agent "vun" ↔ x.role = .agent := by
    change (KrtFormation.Decision.give = .give ∧ x.role = .agent ∧
      [KrtFormation.Element.affix "vun",.base (key x.root) none] =
      [.affix "vun",.base (key x.root) none]) ↔ _
    simp
  cases r with
  | skill =>
    have roots : ((verb x).key = "pru" ∨ (verb x).key = "sṛ" ∨ (verb x).key = "lū") ↔
        (x.root = .pru ∨ x.root = .sr ∨ x.root = .lu) := by
      change (key x.root = _ ∨ key x.root = _ ∨ key x.root = _) ↔ _
      cases x.root <;> decide
    have good : KrtFormation.Feature.proficient ∈ (verb x).features ↔
        ∃ p ∈ x.reports, p.actor = x.actor ∧ p.act = x.act ∧ p.well = true := by
      simp [verb,excellent,List.any_eq_true,and_assoc]
    rw [admits,KrtFormation.exactSkilled.iff_spec]
    change (_ ∈ (verb x).features ∧
      ((verb x).key = "pru" ∨ (verb x).key = "sṛ" ∨ (verb x).key = "lū") ∧
      KrtFormation.Parses (proposal x) .agent "vun") ↔ _
    rw [parse,good,roots]
    simp only [Evidence,Skill,and_assoc,and_left_comm,and_comm]
  | blessing =>
    rw [admits,KrtFormation.exactBlessing.iff_spec,KrtFormation.Blessed]
    change (Wish x ∧ KrtFormation.Parses (proposal x) .agent "vun") ↔ _
    rw [parse,and_comm]
    rfl

def glide (x : Input) : EndingChanges.Glide :=
  ⟨.afterRoot,(Markers.spell (CraftNouns.overt .vun)).toList,x.nasalAt,
    CraftNouns.exponent .vun⟩

def readings (x : Input) : List Reading :=
  if EndingChanges.glideRun (glide x) then
    [Reading.skill,.blessing].filter (admits x)
  else []

-- connects: Panini.Certified.KrtFormation | Panini.Certified.EndingChanges | readings_iff | The same marked vun is proposed on either ground. The actual vu residue must admit the aka used by the builder.
theorem readings_iff (x : Input) (r : Reading) :
    r ∈ readings x ↔ Eligible x r := by
  have all : r ∈ [Reading.skill,.blessing] := by cases r <;> decide
  have glideOk : EndingChanges.glideRun (glide x) = true ↔ 0 ∈ x.nasalAt := by
    rw [EndingChanges.exactYuVu.iff_spec]
    change EndingChanges.YuVu ⟨.afterRoot,['v','u'],x.nasalAt,['a','k','a']⟩ ↔ _
    simp [EndingChanges.YuVu]
  simp only [readings,List.mem_ite_nil_right,glideOk,List.mem_filter,all,true_and,
    admits_iff,Eligible,and_left_comm]

/-- The first five use the old primary builder unchanged. For bhū, which
is absent from its inventory, reuse the same guṇa and ec operations. -/
def build : Root → List CraftNouns.Trace
  | .pru => CraftNouns.build .pru .vun
  | .sr => CraftNouns.build .sr .vun
  | .lu => CraftNouns.build .lu .vun
  | .jiv => CraftNouns.build .jiv .vun
  | .nand => CraftNouns.build .nand .vun
  | .bhu =>
    let g := CraftNouns.grade .vun "BU".toList
    [⟨.vun,g,CraftNouns.junction g (CraftNouns.exponent .vun)⟩]

abbrev Text := List Char

/-- Independent shapes for the radical at the exposed a of aka. -/
def radical : Root → Text
  | .pru => "prav".toList | .sr => "sar".toList | .lu => "lav".toList
  | .jiv => "jIv".toList | .nand => "nand".toList | .bhu => "Bav".toList

structure Site where
  reading : Reading
  left : Text
  slot : Slot
  deriving DecidableEq

def locate (r : Reading) (k : Slot) (t : CraftNouns.Trace) : Option (Reading × Site) :=
  if t.suffix == .vun then
    match t.joined.reverse with
    | 'a' :: 'k' :: 'a' :: back => some (r,⟨r,back.reverse,k⟩)
    | _ => none
  else none

def sites (x : Input) :=
  (readings x).flatMap fun r => (build x.root).filterMap (locate r x.slot)

def Situated (x : Input) (r : Reading) (m : Site) :=
  Eligible x r ∧ m = ⟨r,radical x.root,x.slot⟩

theorem boundary (v : Root) (r : Reading) (k : Slot) :
    (build v).filterMap (locate r k) = [(r,⟨r,radical v,k⟩)] := by
  cases v <;> rfl

private theorem singletonMap {A B : Type} (xs : List A) (f : A → B) :
    xs.flatMap (fun y => [f y]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem sites_eq (x : Input) :
    sites x = (readings x).map (fun r => (r,Site.mk r (radical x.root) x.slot)) := by
  unfold sites
  simp only [boundary]
  exact singletonMap _ (fun r => (r,Site.mk r (radical x.root) x.slot))

-- connects: Panini.Certified.KrtFormation | Panini.Derivation.CraftNouns | sites_iff | Recover the thematic contact from an actual completed primary trace and retain its licensed reading even though the suffix spelling coincides.
theorem sites_iff (x : Input) (r : Reading) (m : Site) :
    (r,m) ∈ sites x ↔ Situated x r m := by
  rw [sites_eq]
  simp only [List.mem_map,readings_iff,Prod.mk.injEq,Situated]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨r,h,rfl,rfl⟩

def primary : Pass Input Reading Site where
  accepts := Domain
  allows := Situated
  run := sites
  checked := sites_iff
  progress x := by
    constructor
    · rintro ⟨h,n,p|p⟩
      · exact ⟨.skill,_,⟨h,n,p⟩,rfl⟩
      · exact ⟨.blessing,_,⟨h,n,p⟩,rfl⟩
    · rintro ⟨r,_,⟨h,n,p⟩,_⟩
      exact ⟨h,n,by cases r with
        | skill => exact .inl p
        | blessing => exact .inr p⟩

/-! Site.left excludes the full aka. The ordinary rule applies at the
k of that suffix when the final a merges with direct āp. In a blessing
the Kāśikā supplement blocks that very proposal. This use of the
supplement is separate from the pronoun rule of 7.3.45. -/

/-- Add the one aspirate absent from the older builder's spelling inventory. -/
def iast (p : Text) :=
  CraftNouns.iast (p.flatMap fun c => if c = 'B' then ['b','h'] else [c])

def stem (m : Site) : Feminines.Stem :=
  {word := iast (m.left ++ ['a','k','a']),suffixName := "vun"}

def target (m : Site) : VrddhiBases.Feminine :=
  {left := m.left,vowel := 'a',next := 'k',position := .affix,following := .ap,
   out := m.left ++ ['i','k','A']}

def preK (m : Site) : Char :=
  if VrddhiBases.apRun (target m) && m.reading != .blessing then 'i' else 'a'

def vowel : Reading → Char
  | .skill => 'i'
  | .blessing => 'a'

theorem direct (m : Site) : Striya.introduce (stem m) .aOrList = true := by
  rw [Striya.introduction]
  refine ⟨⟨rfl,rfl⟩,Or.inr ⟨(iast m.left).toList ++ ['a','k'],?_⟩⟩
  simp [stem,iast,CraftNouns.iast]

-- connects: Panini.Whole.StriyaGround | Panini.Certified.VrddhiBases | priority | The same primary stem admits ṭāp and the ordinary pre-k proposal in either history. The blessing veto alone retains a.
theorem priority (m : Site) :
    Striya.introduce (stem m) .aOrList = true ∧
    VrddhiBases.apRun (target m) = true ∧ preK m = vowel m.reading := by
  have a : VrddhiBases.apRun (target m) = true :=
    (VrddhiBases.exactAp.iff_spec _).mpr ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine ⟨direct m,a,?_⟩
  rw [preK,a]
  cases m.reading <;> rfl

def live (p : Text) (c : Char) := (iast p).toList ++ [c,'k']

def spell (p : Text) (c : Char) (k : Slot) :=
  String.mk (live p c ++ k.tail)

def finish (m : Site) : List (Char × String) :=
  if Striya.introduce (stem m) .aOrList then
    let b := Striya.base (stem m) .aOrList
    (Striya.ending b m.slot.caseOf m.slot.number).filterMap fun u =>
      (Striya.realize (live m.left (preK m)) u).map fun word => (preK m,word)
  else []

def Finished (m : Site) (c : Char) (w : String) :=
  c = vowel m.reading ∧ w = spell m.left c m.slot

-- connects: Panini.Whole.StriyaSlot | Panini.Whole.StriyaSurface | finish_eq | Carry the selected pre-k vowel to the actual ending of this ṭāp base and realize that slot at pause.
theorem finish_eq (m : Site) :
    finish m = [(vowel m.reading,spell m.left (vowel m.reading) m.slot)] := by
  rw [finish,if_pos (direct m)]
  dsimp only
  rw [Striya.once _ _ _ (Striya.basis ..),(priority m).2.2]
  change ((Striya.realize _ m.slot.tag).map _).toList = _
  rw [Striya.realized]
  rfl

def feminine : Pass Site Char String where
  accepts _ := True
  allows := Finished
  run := finish
  checked m c w := by
    rw [finish_eq,List.mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨h,e⟩ => ⟨h,by rw [h]; exact e⟩,
      fun ⟨h,e⟩ => ⟨h,by rw [← h]; exact e⟩⟩
  progress _ := iff_of_true trivial ⟨_,_,rfl,rfl⟩

theorem safe : primary.Feeds feminine := fun _ _ _ _ => trivial
def grammar := primary.chain feminine safe

def Form (x : Input) (w : String) :=
  x.role = .agent ∧ 0 ∈ x.nasalAt ∧
  ((Skill x ∧ w = spell (radical x.root) 'i' x.slot) ∨
   (Wish x ∧ w = spell (radical x.root) 'a' x.slot))

theorem histories (x : Input) (r : Reading) (m : Site) (c : Char) (w : String) :
    ((r,m,c),w) ∈ grammar.run x ↔ Situated x r m ∧ Finished m c w :=
  grammar.checked ..

theorem continues {x : Input} {r : Reading} {m : Site} (h : (r,m) ∈ sites x) :
    ∃ c w, ((r,m,c),w) ∈ grammar.run x :=
  primary.continues feminine safe h

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

def result (x : Input) (r : Reading) := spell (radical x.root) (vowel r) x.slot

theorem words (x : Input) : grammar.outputs x = (readings x).map (result x) := by
  rw [grammar,Pass.outputs_chain]
  change ((sites x).map Prod.snd).flatMap (fun m => (finish m).map Prod.snd) = _
  rw [sites_eq]
  simp only [List.map_map,Function.comp_def,finish_eq,List.map_cons,List.map_nil,
    List.flatMap_map]
  exact singletonMap _ (result x)

-- connects: Panini.Certified.KrtFormation | Panini.Whole.StriyaSurface | sound_complete | Only a matched speaker, agent and event license retention through these four slots. Skill independently licenses the changed vowel on the three roots.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Form x w := by
  rw [words,List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨a,n,e⟩ := (readings_iff x r).mp h
    refine ⟨a,n,?_⟩
    cases r with
    | skill => exact .inl ⟨e,rfl⟩
    | blessing => exact .inr ⟨e,rfl⟩
  · rintro ⟨a,n,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · exact ⟨.skill,(readings_iff ..).mpr ⟨a,n,h⟩,rfl⟩
    · exact ⟨.blessing,(readings_iff ..).mpr ⟨a,n,h⟩,rfl⟩

theorem distinguish (x : Input) {r s : Reading} : result x r = result x s ↔ r = s := by
  simp only [result,spell,live,String.mk.injEq,List.append_cancel_right_eq,
    List.append_cancel_left_eq,List.cons.injEq,and_true]
  cases r <;> cases s <;> decide

theorem readback (x : Input) (r : Reading) :
    result x r ∈ grammar.outputs x ↔ Eligible x r := by
  rw [words,List.mem_map,← readings_iff]
  simp [distinguish]

theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [words,List.length_map,readings]
  split
  · exact List.length_filter_le ..
  · decide

def sample (v : Root) (k : Slot := .subject) : Input :=
  ⟨v,.agent,1,3,5,[⟨3,5,true⟩],[⟨1,3,5⟩],[0],k⟩

theorem cited :
    grammar.outputs (sample .jiv) = ["jīvakā"] ∧
    grammar.outputs (sample .nand) = ["nandakā"] ∧
    grammar.outputs (sample .bhu) = ["bhavakā"] := by
  simp only [words]
  exact ⟨rfl,rfl,rfl⟩

theorem alternatives :
    grammar.outputs (sample .pru) = ["pravikā","pravakā"] ∧
    grammar.outputs (sample .sr .instrument) = ["sarikayā","sarakayā"] ∧
    grammar.outputs (sample .lu .genitive) = ["lavikayoḥ","lavakayoḥ"] ∧
    grammar.outputs (sample .lu .locative) = ["lavikayoḥ","lavakayoḥ"] := by
  simp only [words]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {sample .pru with speaker := 7} = ["pravikā"] ∧
    grammar.outputs {sample .pru with reports := [⟨3,4,true⟩]} = ["pravakā"] ∧
    grammar.outputs {sample .jiv with act := 6} = [] ∧
    grammar.outputs {sample .nand with actor := 4} = [] ∧
    grammar.outputs {sample .bhu with role := .action} = [] ∧
    grammar.outputs {sample .sr with nasalAt := [1]} = [] ∧
    grammar.outputs {sample .lu with wishes := [],reports := [⟨3,5,false⟩,⟨3,5,false⟩]} = [] := by
  simp only [words]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.WishKrt
