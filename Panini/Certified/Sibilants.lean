import Panini.RuleExact
import Panini.Batch.B126

/-!
# Individual changes at 8.3 contacts

The numbering follows the pinned text. The readings use
[the Kāśikā, 8.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/).
The unit tested is the local instruction at an analysed contact in
saṃhitā. The two adjacent positions x and y contribute, respectively,
the left and right portions of the result. The earlier and later
context is preserved. Thus the question checks the actual sounds
inserted or deleted and their morphological attachment. In particular,
adding a sound at the end of the left word differs from prefixing the
same sound to the next word. These are results at the step, prior to
any later devoicing, retroflexion, palatalization, etc.

An option with a retained input represents nonapplication of the change
at this step. It does not exclude later changes. In contexts of an
express alternative to an earlier change, both the earlier result and
the replacement are tested. An instruction whose conditions fail
authorizes no result. Later lexical exceptions and separate vārttikas
are independent unless their interaction is explicitly stated.

Phone supplies vowel length. We project away accent and nasality of
vowels. Pluta has its own tag, as do the two specific breath sounds
of 37 and the two lightly articulated glides of 18.
-/
namespace Panini.Certified.Sibilants

open Batch.B126 (Phone)

inductive Letter where
  | plain (p : Phone)
  | pluta (base : Sound)
  | weakY | weakV
  | anusvara | visarga | jihvamuliya | upadhmaniya
  | other
  deriving DecidableEq

def lit (sym : Sound) := Letter.plain (.p sym)
def aa : Letter := .plain .aa

def base : Letter → Option Sound
  | .plain x => some x.radical
  | .pluta sym => some sym
  | .weakY => some .y
  | .weakV => some .v
  | _ => none

def belongs (x : Letter) (first : Sound) (stop : Nat) :=
  (base x).any (decode first stop).contains

def Among (x : Letter) (xs : List Sound) :=
  ∃ sym, base x = some sym ∧ sym ∈ xs

private theorem range_iff (x : Letter) (first : Sound) (stop : Nat)
    (xs : List Sound) (h : decode first stop = xs) :
    belongs x first stop = true ↔ Among x xs := by
  unfold belongs Among
  cases base x <;> simp [h]

def vowels : List Sound := [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]
def soft : List Sound :=
  [.h,.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n,.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d]
def hard : List Sound := [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s]

def ac (x : Letter) := belongs x .a 4
def ash (x : Letter) := belongs x .a 10
def hal (x : Letter) := belongs x .h 14
def jhal (x : Letter) := belongs x .jh 14
def shar (x : Letter) := belongs x .«ś» 13
def khar (x : Letter) := belongs x .kh 13

def Ac (x : Letter) := Among x vowels
def Ash (x : Letter) := Among x (vowels ++ soft)
def Hal (x : Letter) := Among x (soft ++ hard)
def Jhal (x : Letter) :=
  Among x ([Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d] ++ hard ++ [Sound.h])
def Shar (x : Letter) := Among x [.«ś»,.«ṣ»,.s]
def Khar (x : Letter) := Among x hard

theorem ac_iff (x : Letter) : ac x = true ↔ Ac x :=
  range_iff x .a 4 vowels (by decide)
theorem ash_iff (x : Letter) : ash x = true ↔ Ash x :=
  range_iff x .a 10 (vowels ++ soft) (by decide)
theorem jhal_iff (x : Letter) : jhal x = true ↔ Jhal x :=
  range_iff x .jh 14 ([Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d] ++ hard ++ [Sound.h]) (by decide)
theorem shar_iff (x : Letter) : shar x = true ↔ Shar x :=
  range_iff x .«ś» 13 [.«ś»,.«ṣ»,.s] (by decide)
theorem khar_iff (x : Letter) : khar x = true ↔ Khar x :=
  range_iff x .kh 13 hard (by decide)

theorem hal_iff (x : Letter) : hal x = true ↔ Hal x := by
  have h (sym : Sound) : sym ∈ decode .h 14 ↔ sym ∈ soft ++ hard := by
    cases sym <;> decide
  unfold hal belongs Hal Among
  cases base x <;> simp only [Option.any, List.contains_iff_mem]
  · simp
  · simp only [Option.some.injEq,exists_eq_left']
    apply h

structure Pieces where
  left : List Letter
  right : List Letter
  deriving DecidableEq

structure Contact where
  x : Letter
  y : Letter
  before : List Letter := []
  after : Option Letter := none
  connected : Bool := true
  endPada : Bool := true
  startPada : Bool := true
  out : Pieces

def test (c : Contact) (b : Bool) (results : List Pieces) :=
  c.connected && b && results.contains c.out

theorem test_iff (c : Contact) (b : Bool) (xs : List Pieces) :
    test c b xs = true ↔ c.connected = true ∧ b = true ∧ c.out ∈ xs := by
  simp [test,and_assoc]

def edit (c : Contact) (z : Letter) : Pieces := ⟨[z],[c.y]⟩
def keep (c : Contact) : Pieces := edit c c.x
def erase (c : Contact) : Pieces := ⟨[],[c.y]⟩
def Output (c : Contact) (z : Letter) := c.out = ⟨[z],[c.y]⟩
def Same (c : Contact) := Output c c.x
def Lost (c : Contact) := c.out = ⟨[],[c.y]⟩

def replace (c : Contact) (b : Bool) (z : Letter) := test c b [edit c z]
def choose (c : Contact) (b : Bool) (u v : Letter) := test c b [edit c u,edit c v]

theorem replace_iff (c : Contact) (b : Bool) (z : Letter) :
    replace c b z = true ↔ c.connected = true ∧ b = true ∧ Output c z := by
  simp [replace,test_iff,edit,Output]

theorem choose_iff (c : Contact) (b : Bool) (u v : Letter) :
    choose c b u v = true ↔ c.connected = true ∧ b = true ∧ (Output c u ∨ Output c v) := by
  simp [choose,test_iff,edit,Output]

def propose (x y z : Letter) : Contact := {x,y,out := ⟨[z],[y]⟩}

/-!
## Ru and final glides

At 16 suP is the locative plural specifically. We test its actual
contact with r before any later ṣatva. This is a restriction on 15.
The final r in 17 must originate in ru. The citation keys bhos,
bhagos, aghos identify the three particles. In 18–22 they are still
available after the change to y. The left context provides the
actual preceding sound independently of lexical origin.

The two treatments at 18 are light articulation or deferral, the latter
leaving ordinary y or v available to 19 or 20. The Nyāsa explains three
outcomes after a at 19. At 20 we follow the first reading which deletes
ordinary y but leaves the light articulation of 18. At 22 everyone
agrees on deletion of y, even in the light pronunciation. The consonant
is still in aś, as explained under 17.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.20.htm
-/

inductive Particle where | bhos | bhagos | aghos | other
  deriving DecidableEq
inductive Following where | locPlural | unj | other
  deriving DecidableEq

structure Glide where
  c : Contact
  sourceRu : Bool := false
  particle : Particle := .other
  next : Following := .other

def locative (q : Glide) :=
  let c := q.c
  replace c (c.endPada && c.x == lit .r && c.y == lit .s && q.next == .locPlural)
    (if q.sourceRu then .visarga else lit .r)

def LocativeSpec (q : Glide) :=
  q.c.connected = true ∧ q.c.endPada = true ∧ q.c.x = lit .r ∧
  q.c.y = lit .s ∧ q.next = .locPlural ∧
  ((q.sourceRu = true ∧ Output q.c .visarga) ∨ (q.sourceRu = false ∧ Same q.c))

private def payah : Glide :=
  {c := {propose (lit .r) (lit .s) .visarga with startPada := false},
    sourceRu := true,next := .locPlural}

-- coverage: 8.3.16 | exactLocative | Restrict visarga before locative plural suP to final r from ru, keeping other r unchanged.
-- reading: 8.3.16 | exactLocative | Kāśikā niyama on 15, with suP the particular locative plural ending. | Origin of r, case ending identity, pada status and contact before later ṣatva. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLocative : RuleExact "8.3.16" locative LocativeSpec := by
  refine ⟨?_,⟨payah,by decide⟩,⟨{payah with sourceRu := false},by decide⟩⟩
  intro q
  cases h : q.sourceRu <;> by_cases hx : q.c.x = lit .r <;>
    simp [locative,LocativeSpec,replace_iff,Same,h,hx,and_assoc]

def aBefore (c : Contact) := c.before.getLast?.bind base == some .a
def ABefore (c : Contact) := ∃ z, c.before.getLast? = some z ∧ base z = some .a

def named (q : Glide) :=
  q.particle != .other && q.c.before.getLast? == some (lit .o)

def Named (q : Glide) :=
  (q.particle = .bhos ∨ q.particle = .bhagos ∨ q.particle = .aghos) ∧
  q.c.before.getLast? = some (lit .o)

def left (q : Glide) := aBefore q.c || named q
def Left (q : Glide) := ABefore q.c ∨ Named q

theorem a_iff (c : Contact) : aBefore c = true ↔ ABefore c := by
  cases h : c.before.getLast? <;> simp [aBefore,ABefore,h]

theorem named_iff (q : Glide) : named q = true ↔ Named q := by
  cases h : q.particle <;> simp [named,Named,h]

theorem left_iff (q : Glide) : left q = true ↔ Left q := by
  simp [left,Left,a_iff,named_iff]

def atAsh (c : Contact) := c.endPada && ash c.y
def AtAsh (c : Contact) := c.connected = true ∧ c.endPada = true ∧ Ash c.y

def glideY (q : Glide) :=
  replace q.c (atAsh q.c && q.c.x == lit .r && q.sourceRu && left q) (lit .y)

def GlideYSpec (q : Glide) :=
  AtAsh q.c ∧ q.c.x = lit .r ∧ q.sourceRu = true ∧ Left q ∧ Output q.c (lit .y)

private def bhos : Glide :=
  {c := {propose (lit .r) (lit .a) (lit .y) with before := [lit .bh,lit .o]},
    sourceRu := true,particle := .bhos}

-- coverage: 8.3.17 | exactGlideY | Change final ru to y before aś after an a-vowel or the specified bho, bhago or agho material.
-- reading: 8.3.17 | exactGlideY | Kāśikā including both quantities of a and preserving the ru restriction against lexical r. | Three particle identities, source of r, immediately preceding sound and current saṃhitā contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGlideY : RuleExact "8.3.17" glideY GlideYSpec := by
  refine ⟨?_,⟨bhos,by decide⟩,⟨{bhos with sourceRu := false},by decide⟩⟩
  intro q
  simp [glideY,GlideYSpec,atAsh,AtAsh,ash_iff,left_iff,replace_iff,and_assoc]

def light (x : Letter) :=
  if x = lit .v then Letter.weakV else Letter.weakY

def ordinaryGlide (c : Contact) := [lit .v,lit .y].contains c.x

def soften (q : Glide) :=
  choose q.c (atAsh q.c && left q && ordinaryGlide q.c) q.c.x (light q.c.x)

def LightSpec (q : Glide) :=
  AtAsh q.c ∧ Left q ∧
    ((q.c.x = lit .v ∧ (Same q.c ∨ Output q.c .weakV)) ∨
     (q.c.x = lit .y ∧ (Same q.c ∨ Output q.c .weakY)))

private def dvav : Glide :=
  {c := {propose (lit .v) (lit .a) .weakV with before := [lit .d,lit .v,aa]}}

-- coverage: 8.3.18 | exactLight | Offer a lighter articulation of final y or v in its own place before aś after the prescribed left contexts.
-- reading: 8.3.18 | exactLight | Kāśikā and Nyāsa on Śākaṭāyana, with unaltered glide as deferral to the deletion clauses. | Glide and preceding sound, particle origin and right sound. Light and ordinary realizations are distinguished. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactLight : RuleExact "8.3.18" soften LightSpec := by
  refine ⟨?_,⟨dvav,by decide⟩,⟨{dvav with c := {dvav.c with out := ⟨[.weakY],[lit .a]⟩}},by decide⟩⟩
  intro q
  have hne : lit .v ≠ lit .y := by decide
  by_cases hm : q.c.x = lit .v <;>
    simp [soften,LightSpec,choose_iff,atAsh,AtAsh,ash_iff,left_iff,ordinaryGlide,
      light,Same,hm,hne,and_assoc]

def sakalya (q : Glide) :=
  test q.c (atAsh q.c && aBefore q.c && ordinaryGlide q.c) [erase q.c,keep q.c]

def SakalyaSpec (q : Glide) :=
  AtAsh q.c ∧ ABefore q.c ∧ (q.c.x = lit .v ∨ q.c.x = lit .y) ∧
    (Lost q.c ∨ Same q.c)

private def ka : Glide :=
  {c := {x := lit .y,y := lit .a,before := [lit .k,lit .a],out := ⟨[],[lit .a]⟩}}

-- coverage: 8.3.19 | exactSakalya | Allow deletion or ordinary retention of final y or v after an a-vowel before aś.
-- reading: 8.3.19 | exactSakalya | Nyāsa on Śākalya for the non-light route, preserving both alternatives before specific overrides. | Ordinary glide entering this branch, preceding sound, pada position and next phoneme. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSakalya : RuleExact "8.3.19" sakalya SakalyaSpec := by
  refine ⟨?_,⟨ka,by decide⟩,⟨dvav,by decide⟩⟩
  intro q
  simp [sakalya,SakalyaSpec,atAsh,AtAsh,ash_iff,a_iff,ordinaryGlide,
    test_iff,Lost,Same,Output,erase,keep,edit,and_assoc]


def gargya (q : Glide) :=
  let c := q.c
  test c (atAsh c && named q && [lit .y,Letter.weakY].contains c.x)
    [if c.x = .weakY then keep c else erase c]

def GargyaSpec (q : Glide) :=
  AtAsh q.c ∧ Named q ∧
  ((q.c.x = lit .y ∧ Lost q.c) ∨ (q.c.x = .weakY ∧ Same q.c))

private def bhoY : Glide :=
  {bhos with c := {bhos.c with x := lit .y,out := ⟨[],[lit .a]⟩}}

-- coverage: 8.3.20 | exactGargya | Delete ordinary final y after the o of the three particles before aś while leaving the lightly articulated y.
-- reading: 8.3.20 | exactGargya | Kāśikā and Nyāsa first reading of Gārgya overriding the optional deletion alone, before 22. | Particle identity and preceding o, current pronunciation of y, final position and right sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGargya : RuleExact "8.3.20" gargya GargyaSpec := by
  refine ⟨?_,⟨bhoY,by decide⟩,⟨{bhoY with c := {bhoY.c with out := keep bhoY.c}},by decide⟩⟩
  intro q
  have hne : Letter.weakY ≠ lit .y := by decide
  by_cases h : q.c.x = .weakY <;>
    simp [gargya,GargyaSpec,test_iff,named_iff,atAsh,AtAsh,ash_iff,h,hne,
      keep,Same,Output,Lost,edit,erase,and_assoc]

/-- The following uñ is identified grammatically. We use the vowel's
class, allowing the long nasal pronunciation of the particle. A sound
from the verb veñ alone never supplies this word. -/
def particleU (q : Glide) :=
  let c := q.c
  test c (c.endPada && aBefore c && [lit .y,lit .v,.weakY,.weakV].contains c.x &&
    c.startPada && q.next == .unj && base c.y == some .u) [erase c]

def ParticleSpec (q : Glide) :=
  q.c.connected = true ∧ q.c.endPada = true ∧ ABefore q.c ∧
  (q.c.x = lit .y ∨ q.c.x = lit .v ∨ q.c.x = .weakY ∨ q.c.x = .weakV) ∧
  q.c.startPada = true ∧ q.next = .unj ∧ base q.c.y = some .u ∧ Lost q.c

private def saU : Glide :=
  {c := {x := lit .y,y := lit .u,before := [lit .s,lit .a],out := ⟨[],[lit .u]⟩},next := .unj}

-- coverage: 8.3.21 | exactParticle | Delete final v or y after an a-vowel before the following word uñ.
-- reading: 8.3.21 | exactParticle | Kāśikā nitya reading with uñ as a particle, excluding mere verbal samprasāraṇa. | Particle and pada identity, its pronounced vowel class, preceding vowel and final glide. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactParticle : RuleExact "8.3.21" particleU ParticleSpec := by
  refine ⟨?_,⟨saU,by decide⟩,⟨{saU with next := .other},by decide⟩⟩
  intro q
  simp [particleU,ParticleSpec,test_iff,a_iff,erase,Lost,and_assoc]

def allSchools (q : Glide) :=
  let c := q.c
  test c (atAsh c && hal c.y && left q && [lit .y,Letter.weakY].contains c.x) [erase c]

def AllSpec (q : Glide) :=
  q.c.connected = true ∧ q.c.endPada = true ∧ Among q.c.y soft ∧ Left q ∧
  (q.c.x = lit .y ∨ q.c.x = .weakY) ∧ Lost q.c

private theorem voiced_iff (x : Letter) :
    ash x = true ∧ hal x = true ↔ Among x soft := by
  unfold ash hal belongs Among
  cases base x with
  | none => simp
  | some sym =>
    simp
    cases sym <;> decide

-- coverage: 8.3.22 | exactAll | Delete even light y after the specified left contexts before consonants belonging to aś.
-- reading: 8.3.22 | exactAll | Kāśikā at 17 and 22, with Nyāsa restricting the removed consonant to y and excluding v. | Final position, preceding material, glide pronunciation and following consonant class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactAll : RuleExact "8.3.22" allSchools AllSpec := by
  let h : Glide := {ka with c := {ka.c with x := .weakY,y := lit .h,out := ⟨[],[lit .h]⟩}}
  refine ⟨?_,⟨h,by decide⟩,⟨{h with c := {h.c with x := lit .v}},by decide⟩⟩
  intro q
  simp [allSchools,AllSpec,atAsh,test_iff,← voiced_iff,left_iff,erase,Lost,and_assoc]

/-- The three distinct outputs on the shared input when the ordinary
route and the light pronunciation are considered together. -/
theorem three_ways :
    soften dvav = true ∧ sakalya {dvav with c := {dvav.c with out := keep dvav.c}} = true ∧
    sakalya {dvav with c := {dvav.c with out := erase dvav.c}} = true := by decide

/-!
## Anusvāra

At 23 the previous restriction of hal to the aś consonants has ceased.
At 25 we restore m as a positive instruction excluding the usual change.
At 26–27 the alternative to a specific consonant is the anusvāra of 23,
not arbitrary retention. The additional proposal regarding y, v and l
under 26 is distinct from the hm clause.
-/
def finalM (c : Contact) :=
  replace c (c.endPada && c.x == lit .m && hal c.y) .anusvara

def FinalMSpec (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ c.x = lit .m ∧ Hal c.y ∧ Output c .anusvara

-- coverage: 8.3.23 | exactFinalM | Turn pada-final m into anusvāra before any consonant.
-- reading: 8.3.23 | exactFinalM | Kāśikā ordinary hal without aś restriction, before sam and h exceptions. | Contact sounds, saṃhitā and left pada edge. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFinalM : RuleExact "8.3.23" finalM FinalMSpec := by
  refine ⟨?_,⟨propose (lit .m) (lit .k) .anusvara,by decide⟩,
    ⟨propose (lit .m) (lit .a) .anusvara,by decide⟩⟩
  intro c
  simp [finalM,FinalMSpec,replace_iff,hal_iff,and_assoc]

def internal (c : Contact) :=
  replace c (!c.endPada && [lit .n,lit .m].contains c.x && jhal c.y) .anusvara

def InternalSpec (c : Contact) :=
  c.connected = true ∧ c.endPada = false ∧ (c.x = lit .n ∨ c.x = lit .m) ∧
  Jhal c.y ∧ Output c .anusvara

-- coverage: 8.3.24 | exactInternal | Replace nonfinal dental n and m with anusvāra immediately before jhal.
-- reading: 8.3.24 | exactInternal | Kāśikā retaining m with n but contrasting nonfinal position with 23. | Both phones, saṃhitā, pada status of the target and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactInternal : RuleExact "8.3.24" internal InternalSpec := by
  refine ⟨?_,⟨{propose (lit .n) (lit .s) .anusvara with endPada := false},by decide⟩,
    ⟨propose (lit .n) (lit .s) .anusvara,by decide⟩⟩
  intro c
  simp [internal,InternalSpec,replace_iff,jhal_iff,and_assoc]

structure King where
  c : Contact
  leftEntry : String
  root : String
  suffix : String

def king (q : King) :=
  replace q.c (q.c.endPada && q.c.x == lit .m && q.leftEntry == "sam" &&
    q.c.y == lit .r && q.root == "rāj" && q.suffix == "kvip") (lit .m)

def KingSpec (q : King) :=
  q.c.connected = true ∧ q.c.endPada = true ∧ q.c.x = lit .m ∧ q.leftEntry = "sam" ∧
  q.c.y = lit .r ∧ q.root = "rāj" ∧ q.suffix = "kvip" ∧ Same q.c

private def samrat : King := ⟨propose (lit .m) (lit .r) (lit .m),"sam","rāj","kvip"⟩

-- coverage: 8.3.25 | exactKing | Preserve m of sam specifically before rāj with kvip.
-- reading: 8.3.25 | exactKing | Kāśikā m in place of m as an active block on anusvāra, including material in later derivatives. | Left constituent and right root identities, derivational suffix even when deleted, contact phonemes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactKing : RuleExact "8.3.25" king KingSpec := by
  refine ⟨?_,⟨samrat,by decide⟩,⟨{samrat with suffix := "tṛc"},by decide⟩⟩
  intro q
  by_cases h : q.c.x = lit .m <;> simp [king,KingSpec,replace_iff,Same,h,and_assoc]

def mh (c : Contact) (sym : Sound) :=
  choose c (c.endPada && c.x == lit .m && c.y == lit .h && c.after == some (lit sym))
    (lit sym) .anusvara

def BeforeH (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ c.x = lit .m ∧ c.y = lit .h

def HmSpec (c : Contact) :=
  BeforeH c ∧ c.after = some (lit .m) ∧ (Same c ∨ Output c .anusvara)

def HnSpec (c : Contact) :=
  BeforeH c ∧ c.after = some (lit .n) ∧ (Output c (lit .n) ∨ Output c .anusvara)

private def hm : Contact := {propose (lit .m) (lit .h) (lit .m) with after := some (lit .m)}
private def hn : Contact := {propose (lit .m) (lit .h) (lit .n) with after := some (lit .n)}

-- coverage: 8.3.26 | exactHm | Allow final m itself or anusvāra immediately before h followed by m.
-- reading: 8.3.26 | exactHm | Kāśikā optional m, distinct from the additional y, v and l proposal. | Three adjacent positions, saṃhitā, word end and outcome on the first two sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHm : RuleExact "8.3.26" (fun c => mh c .m) HmSpec := by
  refine ⟨?_,⟨hm,by decide⟩,⟨hn,by decide⟩⟩
  intro c
  by_cases h : c.x = lit .m <;> simp [mh,HmSpec,BeforeH,choose_iff,Same,h,and_assoc]

-- coverage: 8.3.27 | exactHn | Allow n or anusvāra for final m before h followed by n.
-- reading: 8.3.27 | exactHn | Kāśikā with h and vā inherited from 26 and the ordinary 23 outcome as alternative. | Final m, next two sounds, saṃhitā and the proposed contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHn : RuleExact "8.3.27" (fun c => mh c .n) HnSpec := by
  refine ⟨?_,⟨hn,by decide⟩,
    ⟨{hm with after := some (lit .n)},by decide⟩⟩
  intro c
  simp [mh,HnSpec,BeforeH,choose_iff,and_assoc]


/-!
## Four optional augments and one obligatory family

The surviving sound of a kit augment in 28 or 31 is on the left.
Dhuṭ belongs to the word beginning with s. The ṅamuṭ family in 32
is prefixed to the following vowel. At 32 we adopt the alternative
explicitly carrying the locative pade as requiring a vowel-initial
word, thereby excluding an internal suffix of paramadaṇḍin.
-/

def atEnd (c : Contact) (x : Letter) : Pieces := ⟨[c.x,x],[c.y]⟩
def atStart (c : Contact) (x : Letter) : Pieces := ⟨[c.x],[x,c.y]⟩
def OnLeft (c : Contact) (x : Letter) := c.out = ⟨[c.x,x],[c.y]⟩
def OnRight (c : Contact) (x : Letter) := c.out = ⟨[c.x],[x,c.y]⟩

def stops (c : Contact) :=
  let z := if c.x = lit .«ṅ» then lit .k else lit .«ṭ»
  test c (c.endPada && [lit .«ṅ»,lit .«ṇ»].contains c.x && shar c.y) [keep c,atEnd c z]

def StopsSpec (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ Shar c.y ∧
    ((c.x = lit .«ṅ» ∧ (Same c ∨ OnLeft c (lit .k))) ∨
     (c.x = lit .«ṇ» ∧ (Same c ∨ OnLeft c (lit .«ṭ»))))

private def prang : Contact :=
  {x := lit .«ṅ»,y := lit .«ś»,out := ⟨[lit .«ṅ»,lit .k],[lit .«ś»]⟩}

-- coverage: 8.3.28 | exactStops | After final ṅ or ṇ optionally attach k or ṭ respectively on the left before any śar.
-- reading: 8.3.28 | exactStops | Kāśikā corresponding kuk and ṭuk with the augment ending the preceding word. | Actual contact, left edge status and both portions of the proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactStops : RuleExact "8.3.28" stops StopsSpec := by
  refine ⟨?_,⟨prang,by decide⟩,⟨{prang with out := atStart prang (lit .k)},by decide⟩⟩
  intro c
  have hne : lit .«ṅ» ≠ lit .«ṇ» := by decide
  by_cases h : c.x = lit .«ṅ» <;>
    simp [stops,StopsSpec,test_iff,shar_iff,Same,Output,OnLeft,keep,edit,atEnd,h,hne,
      and_assoc,and_left_comm,and_comm]

def dhut (src : Sound) (c : Contact) :=
  test c (c.endPada && c.startPada && c.x == lit src && c.y == lit .s)
    [keep c,atStart c (lit .dh)]

def InitialS (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ c.startPada = true ∧ c.y = lit .s

def DSpec (c : Contact) :=
  InitialS c ∧ c.x = lit .«ḍ» ∧ (Same c ∨ OnRight c (lit .dh))

def NSpec (c : Contact) :=
  InitialS c ∧ c.x = lit .n ∧ (Same c ∨ OnRight c (lit .dh))

private def insertDh (sym : Sound) : Contact :=
  {x := lit sym,y := lit .s,out := ⟨[lit sym],[lit .dh,lit .s]⟩}

-- coverage: 8.3.29 | exactD | Optionally prefix dh to the following s-initial word after final ḍ.
-- reading: 8.3.29 | exactD | Kāśikā dhuṭ as the beginning of the right word, prior to any change of voicing. | Both word-edge analyses, neighboring sounds and split output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactD : RuleExact "8.3.29" (dhut .«ḍ») DSpec := by
  refine ⟨?_,⟨insertDh .«ḍ»,by decide⟩,⟨insertDh .n,by decide⟩⟩
  intro c
  simp [dhut,DSpec,test_iff,InitialS,Same,Output,keep,edit,OnRight,atStart,
    and_assoc,and_left_comm,and_comm]

-- coverage: 8.3.30 | exactN | Extend the optional right-side dh to s after pada-final n.
-- reading: 8.3.30 | exactN | Kāśikā preserving the preceding n, before later devoicing without retroactive ru. | Contact n and s, left and right word boundaries and output split. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactN : RuleExact "8.3.30" (dhut .n) NSpec := by
  refine ⟨?_,⟨insertDh .n,by decide⟩,⟨{insertDh .n with startPada := false},by decide⟩⟩
  intro c
  simp [dhut,NSpec,test_iff,InitialS,Same,Output,keep,edit,OnRight,atStart,
    and_assoc,and_left_comm,and_comm]

def tuk (c : Contact) :=
  test c (c.endPada && c.x == lit .n && c.y == lit .«ś») [keep c,atEnd c (lit .t)]

def TukSpec (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ c.x = lit .n ∧ c.y = lit .«ś» ∧
    (Same c ∨ OnLeft c (lit .t))

-- coverage: 8.3.31 | exactT | Optionally add t at the end of the left word after n before palatal ś.
-- reading: 8.3.31 | exactT | Kāśikā tuk attached to n ahead of later assimilation and replacement of ś. | Pada end, actual right sibilant and candidate pieces. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactT : RuleExact "8.3.31" tuk TukSpec := by
  let ex : Contact := {x := lit .n,y := lit .«ś»,out := ⟨[lit .n,lit .t],[lit .«ś»]⟩}
  refine ⟨?_,⟨ex,by decide⟩,⟨{ex with out := atStart ex (lit .t)},by decide⟩⟩
  intro c
  simp [tuk,TukSpec,test_iff,Same,Output,OnLeft,atEnd,keep,edit,and_assoc]

def short : Letter → Bool
  | .plain x => x.short
  | _ => false

def Short (x : Letter) :=
  x = lit .a ∨ x = lit .i ∨ x = lit .u ∨ x = lit .«ṛ» ∨ x = lit .«ḷ»

theorem short_iff (x : Letter) : short x = true ↔ Short x := by
  unfold Short
  cases x with
  | plain p =>
    cases p with
    | p sym => cases sym <;> decide
    | _ => decide
  | _ => simp [lit,short]

def shortBefore (c : Contact) := c.before.getLast?.any short
def ShortBefore (c : Contact) := ∃ x, c.before.getLast? = some x ∧ Short x

theorem short_before (c : Contact) : shortBefore c = true ↔ ShortBefore c := by
  cases h : c.before.getLast? <;> simp [shortBefore,ShortBefore,h,short_iff]

def nasalCopy (c : Contact) :=
  test c (c.endPada && c.startPada && shortBefore c &&
    [lit .«ṅ»,lit .«ṇ»,lit .n].contains c.x && ac c.y) [atStart c c.x]

def CopySpec (c : Contact) :=
  c.connected = true ∧ c.endPada = true ∧ c.startPada = true ∧ ShortBefore c ∧
  Ac c.y ∧ ((c.x = lit .«ṅ» ∧ OnRight c (lit .«ṅ»)) ∨
    (c.x = lit .«ṇ» ∧ OnRight c (lit .«ṇ»)) ∨ (c.x = lit .n ∧ OnRight c (lit .n)))

private def kurvan : Contact :=
  {x := lit .n,y := lit .a,before := [lit .a],out := ⟨[lit .n],[lit .n,lit .a]⟩}

-- coverage: 8.3.32 | exactCopy | After short vowel and final ṅ, ṇ or n prepend the corresponding nasal to a vowel-initial word obligatorily.
-- reading: 8.3.32 | exactCopy | Kāśikā carrying pade on the right and taking ṅam as the three-item ordered correspondence. | Both word edges, vowel quantity before the nasal, actual nasal and following sound, split output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactCopy : RuleExact "8.3.32" nasalCopy CopySpec := by
  refine ⟨?_,⟨kurvan,by decide⟩,⟨{kurvan with before := [aa]},by decide⟩⟩
  intro c
  by_cases h : c.x = lit .«ṅ» <;> by_cases k : c.x = lit .«ṇ» <;>
    by_cases n : c.x = lit .n <;>
      simp_all [nasalCopy,CopySpec,test_iff,short_before,ac_iff,OnRight,atStart,and_assoc]

/- In 33 the contact x,y is the final consonant and the word uñ.
The immediately following vowel is an additional unchanged condition.
This option, despite pragṛhya, does not feed back to the m rule. -/
def may (x : Letter) := belongs x .m 12

def May (x : Letter) :=
  Among x ([Sound.m,.«ṅ»,.«ṇ»,.n,.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,
    .kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p])

theorem may_iff (x : Letter) : may x = true ↔ May x :=
  range_iff x .m 12 [Sound.m,.«ṅ»,.«ṇ»,.n,.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,
    .kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p] (by decide)

def unj (q : Glide) :=
  let c := q.c
  test c (c.endPada && may c.x && c.startPada && q.next == .unj &&
    base c.y == some .u && c.after.any ac) [keep c,⟨[c.x],[lit .v]⟩]

def UnjSpec (q : Glide) :=
  q.c.connected = true ∧ q.c.endPada = true ∧ May q.c.x ∧ q.c.startPada = true ∧
  q.next = .unj ∧ base q.c.y = some .u ∧ (∃ x, q.c.after = some x ∧ Ac x) ∧
  (Same q.c ∨ q.c.out = ⟨[q.c.x],[lit .v]⟩)

private def kimU : Glide :=
  {next := .unj,c := {x := lit .m,y := lit .u,after := some (lit .a),out := ⟨[lit .m],[lit .v]⟩}}

-- coverage: 8.3.33 | exactUnj | Offer v for uñ after a final may consonant when another vowel follows, leaving the preceding consonant intact.
-- reading: 8.3.33 | exactUnj | Kāśikā exception to pragṛhya with no retrospective anusvāra for preceding m. | Full may class from the table, word uñ, following sound, connected speech and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactUnj : RuleExact "8.3.33" unj UnjSpec := by
  refine ⟨?_,⟨kimU,by decide⟩,⟨{kimU with c := {kimU.c with after := none}},by decide⟩⟩
  intro q
  cases h : q.c.after <;>
    simp [unj,UnjSpec,test_iff,may_iff,h,ac_iff,Same,Output,keep,edit,and_assoc]



/-!
## Basic visarga operations

We retain s as such before any later assimilation, including when the
following śar has another place of articulation. At 35 retention is an
active prohibition. The local 36 test gives the alternatives of the
sūtra before the separate proposed deletion in śar + khar. In particular
it is not an algorithm for resolving all overlaps in clusters. The
contrast between 35 and 37 **is** explicit: 37 does not defeat 35.
-/
def fromH (c : Contact) := c.endPada && c.x == .visarga
def FromH (c : Contact) := c.connected = true ∧ c.endPada = true ∧ c.x = .visarga

def dental (c : Contact) := replace c (fromH c && khar c.y) (lit .s)
def DentalSpec (c : Contact) := FromH c ∧ Khar c.y ∧ Output c (lit .s)

-- coverage: 8.3.34 | exactDental | Replace final visarga by dental s before a khar at the general step.
-- reading: 8.3.34 | exactDental | Kāśikā retaining the khar environment before subsequent exceptions and place assimilation. | Left pada boundary, actual sounds and proposed edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactDental : RuleExact "8.3.34" dental DentalSpec := by
  refine ⟨?_,⟨propose .visarga (lit .t) (lit .s),by decide⟩,
    ⟨propose .visarga (lit .d) (lit .s),by decide⟩⟩
  intro c
  simp [dental,DentalSpec,fromH,FromH,replace_iff,khar_iff,and_assoc]

def NextShar (c : Contact) := ∃ z, c.after = some z ∧ Shar z

theorem next_shar (c : Contact) : c.after.any shar = true ↔ NextShar c := by
  cases h : c.after <;> simp [NextShar,h,shar_iff]

def cluster (c : Contact) :=
  replace c (fromH c && khar c.y && c.after.any shar) .visarga

def ClusterSpec (c : Contact) := FromH c ∧ Khar c.y ∧ NextShar c ∧ Same c

private def ksa : Contact :=
  {propose .visarga (lit .k) .visarga with after := some (lit .«ṣ»)}

-- coverage: 8.3.35 | exactCluster | Require visarga to remain before khar followed by a sibilant, blocking both special breath sounds.
-- reading: 8.3.35 | exactCluster | Kāśikā visarga itself as the prescribed replacement for an already present visarga. | Boundary, right sound, immediately following sound and candidate output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactCluster : RuleExact "8.3.35" cluster ClusterSpec := by
  refine ⟨?_,⟨ksa,by decide⟩,⟨{ksa with out := edit ksa .jihvamuliya},by decide⟩⟩
  intro c
  by_cases h : c.x = .visarga <;>
    simp [cluster,ClusterSpec,fromH,FromH,replace_iff,khar_iff,next_shar,Same,h,and_assoc]

def hiss (c : Contact) :=
  choose c (fromH c && shar c.y) .visarga (lit .s)

def HissSpec (c : Contact) := FromH c ∧ Shar c.y ∧ (Same c ∨ Output c (lit .s))

-- coverage: 8.3.36 | exactHiss | Allow visarga or dental s before ś, ṣ and s as the local optional replacement.
-- reading: 8.3.36 | exactHiss | Kāśikā principal vā śari clause prior to assimilation and the separate śar-khar deletion proposal. | Actual word end and sibilant, saṃhitā and proposed pronunciation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHiss : RuleExact "8.3.36" hiss HissSpec := by
  refine ⟨?_,⟨propose .visarga (lit .«ṣ») .visarga,by decide⟩,
    ⟨propose .visarga (lit .t) .visarga,by decide⟩⟩
  intro c
  by_cases h : c.x = .visarga <;>
    simp [hiss,HissSpec,fromH,FromH,choose_iff,shar_iff,Same,h,and_assoc]

def back (x : Letter) := [lit .k,lit .kh].contains x
def lip (x : Letter) := [lit .p,lit .ph].contains x
def stop (x : Letter) := back x || lip x

def Back (x : Letter) := x = lit .k ∨ x = lit .kh
def Lip (x : Letter) := x = lit .p ∨ x = lit .ph
def Stop (x : Letter) := Back x ∨ Lip x

theorem back_iff (x : Letter) : back x = true ↔ Back x := by simp [back,Back]
theorem lip_iff (x : Letter) : lip x = true ↔ Lip x := by simp [lip,Lip]
theorem stop_iff (x : Letter) : stop x = true ↔ Stop x := by
  simp [stop,Stop,back_iff,lip_iff]

theorem distinct_places (x : Letter) (h : Back x) : ¬Lip x := by
  rcases h with rfl | rfl <;> simp [Lip,lit]

def breath (c : Contact) :=
  choose c (fromH c && stop c.y && !c.after.any shar)
    .visarga (if back c.y then .jihvamuliya else .upadhmaniya)

def BreathSpec (c : Contact) :=
  FromH c ∧ ¬NextShar c ∧
  ((Back c.y ∧ (Same c ∨ Output c .jihvamuliya)) ∨
   (Lip c.y ∧ (Same c ∨ Output c .upadhmaniya)))

-- coverage: 8.3.37 | exactBreath | Offer jihvāmūlīya before k or kh and upadhmānīya before p or ph alongside visarga, respecting 35.
-- reading: 8.3.37 | exactBreath | Kāśikā ku and pu within khar, with ca retaining visarga and the śar-parā prohibition taking precedence. | Pada end, current and following segments, distinct breath sounds and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactBreath : RuleExact "8.3.37" breath BreathSpec := by
  refine ⟨?_,⟨propose .visarga (lit .ph) .upadhmaniya,by decide⟩,⟨ksa,by decide⟩⟩
  intro c
  by_cases h : Back c.y
  · have hn := distinct_places _ h
    by_cases hx : c.x = .visarga <;>
      simp [breath,BreathSpec,fromH,FromH,choose_iff,stop_iff,Stop,back_iff,
        ← Bool.not_eq_true,next_shar,Same,h,hn,hx,and_assoc]
  · by_cases hx : c.x = .visarga <;>
      simp [breath,BreathSpec,fromH,FromH,choose_iff,stop_iff,Stop,back_iff,
        ← Bool.not_eq_true,next_shar,Same,h,hx,and_assoc,and_left_comm,and_comm]

theorem cluster_excludes_breath (c : Contact) (h : cluster c = true) :
    breath c = false := by
  have hs := ((exactCluster.iff_spec c).mp h).2.2.1
  simp [breath,choose,test,(next_shar c).mpr hs]


/-!
## Non-word-initial suffixes and lexical visargas

The k or p class before which visarga occurs is still restricted to
khar. A suffix may have an initial k while not beginning a pada. At
38–39 we take the four suffixes in the commentary, with the exclusions
for indeclinables and non-ru before kāmyac. We distinguish the simple
s instruction of 38 from the override of 39. The additional discussion
of upadhmānīya in one analysis of ubj is separate from this visarga rule.

The field before in all contacts records the **immediately preceding**
material visible at this step. Thus at 41 the short source i or u
is still visible if a subsequent, external strengthening or pluta is
invisible under the Kāśikā account. The source classification excludes
affix visargas and also the r of the joint substitution in mātur,
pitur under 6.1.111. The two lexical exclusions of the vārttika use
the keys pum and muhus.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.38.htm
* https://sanskritvidya.com/panini/8/3/39
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.41.htm
-/
def afterH (c : Contact) := fromH c && stop c.y
def AfterH (c : Contact) := FromH c ∧ Stop c.y

def changeH (c : Contact) (b : Bool) (z : Letter) :=
  replace c (afterH c && b) z

def varyH (c : Contact) (b : Bool) (z : Letter) :=
  choose c (afterH c && b) z .visarga

theorem changeH_iff (c : Contact) (b : Bool) (z : Letter) :
    changeH c b z = true ↔ AfterH c ∧ b = true ∧ Output c z := by
  simp [changeH,afterH,AfterH,replace_iff,stop_iff,fromH,FromH,and_assoc]

theorem varyH_iff (c : Contact) (b : Bool) (z : Letter) :
    varyH c b z = true ↔ AfterH c ∧ b = true ∧ (Output c z ∨ Same c) := by
  by_cases h : c.x = .visarga <;>
    simp [varyH,afterH,AfterH,choose_iff,stop_iff,fromH,FromH,Same,h,and_assoc]

/-- The later Ṇ marker is meant here, including h and the semivowels. -/
def inClass (x : Letter) := belongs x .i 6
def InClass (x : Letter) :=
  Among x [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l]

theorem in_iff (x : Letter) : inClass x = true ↔ InClass x :=
  range_iff x .i 6 [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] (by decide)

inductive Suffix where | pasha | kalpa | ka | kamyac | other
  deriving DecidableEq

structure Derivative where
  c : Contact
  affix : Suffix
  avyaya : Bool
  fromRu : Bool

def environment (q : Derivative) :=
  !q.c.startPada && !q.avyaya &&
  match q.affix with
  | .pasha => q.c.y == lit .p
  | .kalpa | .ka => q.c.y == lit .k
  | .kamyac => q.c.y == lit .k && q.fromRu
  | .other => false

def Environment (q : Derivative) :=
  q.c.startPada = false ∧ q.avyaya = false ∧
    ((q.affix = .pasha ∧ q.c.y = lit .p) ∨
     ((q.affix = .kalpa ∨ q.affix = .ka ∨ (q.affix = .kamyac ∧ q.fromRu = true)) ∧
       q.c.y = lit .k))

theorem environment_iff (q : Derivative) : environment q = true ↔ Environment q := by
  cases h : q.affix <;> simp [environment,Environment,h,and_assoc,and_comm,and_left_comm]

def basicSuffix (q : Derivative) := changeH q.c (environment q) (lit .s)
def SuffixSpec (q : Derivative) := AfterH q.c ∧ Environment q ∧ Output q.c (lit .s)

private def payas : Derivative :=
  ⟨{propose .visarga (lit .k) (lit .s) with startPada := false,before := [lit .a]},
   .kamyac,false,true⟩

-- coverage: 8.3.38 | exactSuffix | Replace visarga by s before non-pada-initial pāśa, kalpa, ka and kāmyac with the two restrictions, prior to 39.
-- reading: 8.3.38 | exactSuffix | Kāśikā with anavyaya and ru-only kāmya conditions, apart from the separate upadhmānīya supplement. | Specific suffix, word boundary, indeclinability and ru provenance, sounds and outcome. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSuffix : RuleExact "8.3.38" basicSuffix SuffixSpec := by
  refine ⟨?_,⟨payas,by decide⟩,⟨{payas with fromRu := false},by decide⟩⟩
  intro q
  simp [basicSuffix,SuffixSpec,changeH_iff,environment_iff]

def retroSuffix (q : Derivative) :=
  changeH q.c (environment q && q.c.before.getLast?.any inClass) (lit .«ṣ»)

def RetroSuffixSpec (q : Derivative) :=
  AfterH q.c ∧ Environment q ∧
    (∃ x, q.c.before.getLast? = some x ∧ InClass x) ∧ Output q.c (lit .«ṣ»)

private def sarpisKa : Derivative :=
  ⟨{propose .visarga (lit .k) (lit .«ṣ») with startPada := false,before := [lit .i]},
    .ka,false,true⟩

-- coverage: 8.3.39 | exactRetroSuffix | Override dental s with ṣ when iṇ precedes the visarga in the four noninitial suffix contexts.
-- reading: 8.3.39 | exactRetroSuffix | Kāśikā retaining apadādau with the four suffixes and the preceding restrictions. The later Ṇ closes iṇ. | Same suffix, ru and word analysis as 38 with the immediately preceding sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactRetroSuffix : RuleExact "8.3.39" retroSuffix RetroSuffixSpec := by
  refine ⟨?_,⟨sarpisKa,by decide⟩,⟨{sarpisKa with avyaya := true},by decide⟩⟩
  intro q
  cases h : q.c.before.getLast? <;>
    simp [retroSuffix,RetroSuffixSpec,changeH_iff,environment_iff,in_iff,h,and_assoc]

inductive Origin where
  | lexical
  | suffix (name : String)
  | jointR
  deriving DecidableEq

inductive Relation where | independent | interdependent | compound
  deriving DecidableEq

structure Word where
  c : Contact
  entry : String
  following : String := ""
  origin : Origin := .lexical
  gati : Bool := false
  repetitions : Bool := false
  relation : Relation := .independent
  fromSecondMember : Bool := false
  avyaya : Bool := false

def asGati (q : Word) :=
  changeH q.c (q.gati && ["namas","puras"].contains q.entry) (lit .s)

def GatiSpec (q : Word) :=
  AfterH q.c ∧ q.gati = true ∧ (q.entry = "namas" ∨ q.entry = "puras") ∧
  Output q.c (lit .s)

private def worship : Word :=
  {c := {propose .visarga (lit .k) (lit .s) with before := [lit .a]},
    entry := "namas",gati := true,following := "kṛ"}

-- coverage: 8.3.40 | exactGati | Substitute s for visarga of namas and puras when designated gati before ku or pu in khar.
-- reading: 8.3.40 | exactGati | Kāśikā requiring gati status and excluding mere homophony. | Left entry with actual gati designation and the two contact sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGati : RuleExact "8.3.40" asGati GatiSpec := by
  refine ⟨?_,⟨worship,by decide⟩,⟨{worship with gati := false},by decide⟩⟩
  intro q
  simp [asGati,GatiSpec,changeH_iff,and_assoc]

def shortIU (c : Contact) :=
  [some (lit .i),some (lit .u)].contains c.before.getLast?

def ShortIU (c : Contact) :=
  c.before.getLast? = some (lit .i) ∨ c.before.getLast? = some (lit .u)

theorem iu_iff (c : Contact) : shortIU c = true ↔ ShortIU c := by
  simp [shortIU,ShortIU]

def nonSuffix (q : Word) :=
  changeH q.c (shortIU q.c && q.origin == .lexical &&
    !["pum","muhus"].contains q.entry) (lit .«ṣ»)

def NonSuffixSpec (q : Word) :=
  AfterH q.c ∧ ShortIU q.c ∧ q.origin ≠ .jointR ∧
    (∀ name, q.origin ≠ .suffix name) ∧ q.entry ≠ "pum" ∧
    q.entry ≠ "muhus" ∧ Output q.c (lit .«ṣ»)

private def nis : Word :=
  {entry := "nis",c := {propose .visarga (lit .k) (lit .«ṣ») with before := [lit .i]}}

-- coverage: 8.3.41 | exactNonSuffix | Require ṣ for lexical visarga after short i or u in the ku-pu setting, excluding joint r, pum and muhus.
-- reading: 8.3.41 | exactNonSuffix | Kāśikā with the bhrātuṣputra inference and lexical veto, at the stage before external vṛddhi or pluta is visible. | Visarga origin, lexical entry and short vowel visible at this stage, contact and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactNonSuffix : RuleExact "8.3.41" nonSuffix NonSuffixSpec := by
  refine ⟨?_,⟨nis,by decide⟩,
    ⟨{nis with
      entry := "mātṛ",origin := .jointR,
      c := {nis.c with before := [lit .u]}},by decide⟩⟩
  intro q
  cases h : q.origin <;>
    simp [nonSuffix,NonSuffixSpec,changeH_iff,iu_iff,h,← Bool.not_eq_true,
      not_or,and_assoc]

def across (q : Word) := varyH q.c (q.entry == "tiras" && q.gati) (lit .s)
def AcrossSpec (q : Word) :=
  AfterH q.c ∧ q.entry = "tiras" ∧ q.gati = true ∧ (Output q.c (lit .s) ∨ Same q.c)

-- coverage: 8.3.42 | exactAcross | Allow either s or visarga for tiras as gati in the same ku-pu context.
-- reading: 8.3.42 | exactAcross | Kāśikā retaining gati status specifically for tiras. | Lexical and gati analysis with the actual stop and split result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactAcross : RuleExact "8.3.42" across AcrossSpec := by
  refine ⟨?_,⟨{worship with entry := "tiras"},by decide⟩,
    ⟨{worship with entry := "tiras",gati := false},by decide⟩⟩
  intro q
  simp [across,AcrossSpec,varyH_iff,and_assoc]

def times (q : Word) :=
  varyH q.c (q.repetitions &&
    [(some (lit .i),"dvis"),(some (lit .i),"tris"),(some (lit .u),"catur")].contains
      (q.c.before.getLast?,q.entry)) (lit .«ṣ»)

def TimesSpec (q : Word) :=
  AfterH q.c ∧ q.repetitions = true ∧
    (((q.entry = "dvis" ∨ q.entry = "tris") ∧ q.c.before.getLast? = some (lit .i)) ∨
      (q.entry = "catur" ∧ q.c.before.getLast? = some (lit .u))) ∧
    (Output q.c (lit .«ṣ») ∨ Same q.c)

private def four : Word :=
  {entry := "catur",repetitions := true,
    c := {propose .visarga (lit .k) .visarga with before := [lit .u]}}

-- coverage: 8.3.43 | exactTimes | Offer ṣ or visarga for dvis, tris and catur denoting repetition before the permitted stops.
-- reading: 8.3.43 | exactTimes | Kāśikā retaining the repetition sense even under affix loss in catur, excluding cardinal compounds. | Left formation and interpretation, visible short vowel and ku-pu contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactTimes : RuleExact "8.3.43" times TimesSpec := by
  refine ⟨?_,⟨four,by decide⟩,⟨{four with repetitions := false},by decide⟩⟩
  intro q
  simp [times,TimesSpec,varyH_iff,or_and_right,or_assoc,and_assoc,and_comm,and_left_comm]



/-!
## Syntactic dependence and compounds

At 44–45 is and us are affixes, determined by history independently
of spelling. We follow the vyapekṣā reading of sāmarthya at 44, as
specified under 45. The dependency is between independent words,
so paramasarpis may qualify before a related verb but not within
paramasarpis-kuṇḍikā. At 45–47 the current junction must instead be
within a compound and the left visarga must not itself be in a
subordinate compound's latter member. The lexical keys for the right
constituent at 46 are root or nominal base identities. They include
their gender derivatives, for instance kumbha includes kumbhī and
pātra includes pātrī. The same convention includes padī under pada.

At 48 the Nyāsa expressly treats kaskādi as an ākṛtigaṇa. Lexical
analysis supplies gaṇa records for formations and the serial numbers
of their constituent junctions. The list may contain unrelated records.
A record carries no replacement sound. We use the Bhāṣya and Vṛtti
inventory described in the Nyāsa, excluding the alternative additions
of sarpis-kuṇḍikā etc. as nested overrides by the Pārāyaṇikas.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.48.htm
-/

def isUs (q : Word) :=
  [Origin.suffix "is",.suffix "us"].contains q.origin

def IsUs (q : Word) :=
  (q.origin = .suffix "is" ∨ q.origin = .suffix "us")

def compound (q : Word) := q.relation == .compound && !q.fromSecondMember
def Compound (q : Word) := q.relation = .compound ∧ q.fromSecondMember = false

theorem is_us (q : Word) : isUs q = true ↔ IsUs q := by simp [isUs,IsUs]
theorem compound_iff (q : Word) : compound q = true ↔ Compound q := by
  simp [compound,Compound]

def dependent (q : Word) :=
  varyH q.c (q.relation == .interdependent && isUs q) (lit .«ṣ»)

def DependentSpec (q : Word) :=
  AfterH q.c ∧ q.relation = .interdependent ∧ IsUs q ∧
  (Output q.c (lit .«ṣ») ∨ Same q.c)

def joined (q : Word) := changeH q.c (compound q && isUs q) (lit .«ṣ»)

def JoinedSpec (q : Word) :=
  AfterH q.c ∧ Compound q ∧ IsUs q ∧ Output q.c (lit .«ṣ»)

private def butter : Word :=
  {c := {propose .visarga (lit .k) (lit .«ṣ») with before := [lit .i]},
    entry := "sarpis",following := "kṛ",origin := .suffix "is",relation := .interdependent}

private def butterPot : Word := {butter with relation := .compound,following := "kuṇḍikā"}

-- coverage: 8.3.44 | exactDependent | Allow ṣ or visarga after the affix is or us in syntactic interdependence, excluding the compound relation.
-- reading: 8.3.44 | exactDependent | Kāśikā vyapekṣā reading as explained under 45, including an already compounded first word. | Origin of visarga in one of the two affixes, syntactic relation of the words and stop contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactDependent : RuleExact "8.3.44" dependent DependentSpec := by
  refine ⟨?_,⟨butter,by decide⟩,⟨butterPot,by decide⟩⟩
  intro q
  simp [dependent,DependentSpec,varyH_iff,is_us,and_assoc]

-- coverage: 8.3.45 | exactJoined | Require ṣ from is or us in a compound except when the visarga lies in a nested latter member.
-- reading: 8.3.45 | exactJoined | Kāśikā and Nyāsa denying fallback to the 44 option for that nested compound. | Affix provenance, analysis of the two compound boundaries and actual contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactJoined : RuleExact "8.3.45" joined JoinedSpec := by
  refine ⟨?_,⟨butterPot,by decide⟩,⟨{butterPot with fromSecondMember := true},by decide⟩⟩
  intro q
  simp [joined,JoinedSpec,changeH_iff,is_us,compound_iff,and_assoc]

theorem no_nested_fallback (q : Word) (h : q.relation = .compound)
    (h' : q.fromSecondMember = true) : dependent q = false ∧ joined q = false := by
  simp [dependent,joined,compound,h,h',varyH,changeH,replace,choose,test]

def seven (q : Word) :=
  changeH q.c (compound q && !q.avyaya && q.c.before.getLast? == some (lit .a) &&
    ["kṛ","kam","kaṃsa","kumbha","pātra","kuśā","karṇī"].contains q.following) (lit .s)

def SevenSpec (q : Word) :=
  AfterH q.c ∧ Compound q ∧ q.avyaya = false ∧
  (∃ pre, q.c.before = pre ++ [lit .a]) ∧
  (q.following = "kṛ" ∨ q.following = "kam" ∨ q.following = "kaṃsa" ∨
   q.following = "kumbha" ∨ q.following = "pātra" ∨ q.following = "kuśā" ∨
   q.following = "karṇī") ∧ Output q.c (lit .s)

private def ironPot : Word :=
  {c := {propose .visarga (lit .k) (lit .s) with before := [lit .a]},
    entry := "ayas",following := "kumbha",relation := .compound}

-- coverage: 8.3.46 | exactSeven | Require s after short a of a declinable first member before seven root or nominal families, with the nested exception.
-- reading: 8.3.46 | exactSeven | Kāśikā including gender derivatives under their nominal bases and carrying the compound restrictions. | Immediate vowel, indeclinability, both compound boundaries, underlying right root or nominal entry and stop contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSeven : RuleExact "8.3.46" seven SevenSpec := by
  refine ⟨?_,⟨ironPot,by decide⟩,⟨{ironPot with avyaya := true},by decide⟩⟩
  intro q
  simp [seven,SevenSpec,changeH_iff,compound_iff,List.getLast?_eq_some_iff,and_assoc]

def pada (q : Word) :=
  changeH q.c (compound q && ["adhas","śiras"].contains q.entry && q.following == "pada") (lit .s)

def PadaSpec (q : Word) :=
  AfterH q.c ∧ Compound q ∧ (q.entry = "adhas" ∨ q.entry = "śiras") ∧
  q.following = "pada" ∧ Output q.c (lit .s)

private def foot : Word :=
  {c := {propose .visarga (lit .p) (lit .s) with before := [lit .a]},
    entry := "adhas",following := "pada",avyaya := true,relation := .compound}

-- coverage: 8.3.47 | exactPada | Require s for adhas or śiras before pada in the compound setting, excluding a nested latter member.
-- reading: 8.3.47 | exactPada | Kāśikā lexical extension including adhas despite indeclinability and padī under pada. | Two constituent identities, positions in the compound structure and actual sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPada : RuleExact "8.3.47" pada PadaSpec := by
  refine ⟨?_,⟨foot,by decide⟩,⟨{foot with relation := .independent},by decide⟩⟩
  intro q
  simp [pada,PadaSpec,changeH_iff,compound_iff,and_assoc]

structure GanaRecord where
  className : String
  formation : Nat
  junction : Nat
  deriving DecidableEq

structure Lexical where
  c : Contact
  records : List GanaRecord
  formation : Nat
  junction : Nat

def kaska (q : Lexical) :=
  changeH q.c (q.records.contains ⟨"kaskādi",q.formation,q.junction⟩)
    (if q.c.before.getLast?.any inClass then lit .«ṣ» else lit .s)

def InBefore (c : Contact) := ∃ x, c.before.getLast? = some x ∧ InClass x

theorem before_in (c : Contact) : c.before.getLast?.any inClass = true ↔ InBefore c := by
  cases h : c.before.getLast? <;> simp [InBefore,h,in_iff]

def KaskaSpec (q : Lexical) :=
  AfterH q.c ∧ (∃ r ∈ q.records, r.className = "kaskādi" ∧
    r.formation = q.formation ∧ r.junction = q.junction) ∧
  ((InBefore q.c ∧ Output q.c (lit .«ṣ»)) ∨ (¬ InBefore q.c ∧ Output q.c (lit .s)))

theorem record_iff (q : Lexical) :
    q.records.contains ⟨"kaskādi",q.formation,q.junction⟩ = true ↔
    ∃ r ∈ q.records, r.className = "kaskādi" ∧
      r.formation = q.formation ∧ r.junction = q.junction := by
  rw [List.contains_iff_mem]
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl,rfl⟩
  · rintro ⟨⟨name,f,j⟩,h,h1,h2,h3⟩
    simp only at h1 h2 h3
    subst name f j
    exact h

-- coverage: 8.3.48 | exactKaska | Give kaskādi visargas ṣ after iṇ and s otherwise at the marked lexical junction before ku or pu.
-- reading: 8.3.48 | exactKaska | Nyāsa open ākṛtigaṇa with the Bhāṣya and Vṛtti inventory, excluding the Pārāyaṇika expansion. | Upstream lexical gaṇa records with formation and junction identifiers, preceding phone and actual contact. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.48.htm
theorem exactKaska : RuleExact "8.3.48" kaska KaskaSpec := by
  let ex : Lexical := ⟨{propose .visarga (lit .p) (lit .«ṣ») with before := [lit .u]},
    [⟨"kaskādi",7,1⟩],7,1⟩
  refine ⟨?_,⟨ex,by decide⟩,⟨{ex with junction := 2},by decide⟩⟩
  intro q
  rw [kaska,KaskaSpec,changeH_iff,record_iff]
  by_cases h : InBefore q.c <;> simp [before_in,h]


end Panini.Certified.Sibilants
