import Panini.RuleExact
import Panini.Certified.Sibilants
import Panini.Certified.Retroflexion

/-!
# Sources of ru, visarga and constraints on ṣatva

The [Puṣpā Kāśikā, 8.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
supplies our readings, with alternatives indicated below. Numbers
follow the project text. Puṣpā prints the content of 99 and 100 in
the gaṇa discussion at 98, so the following numbers in that edition
are two lower. We align by wording throughout.

A grant, optional substitution and countermand each describe one
step. A negative condition on ṣatva, for instance, authorizes the
retained dental in its domain, without adjudicating a different
proposal at the same spot. An instruction grants nothing outside
its scope. Formations, identities, dependencies and visible sound
sequences represent a grammatical parse. Accents are omitted. Lexical
keys in IAST identify the cited items through ordinary contextual
variation, not mere homophones.
-/

namespace Panini.Certified.SibilantLimits

open Batch.B126 (Phone)

inductive Register where | ordinary | rc | yajus | otherVedic
  deriving DecidableEq

def vedic (v : Register) := v != .ordinary
def Vedic (v : Register) := v = .rc ∨ v = .yajus ∨ v = .otherVedic

theorem vedic_iff (v : Register) : vedic v = true ↔ Vedic v := by
  cases v <;> simp [vedic,Vedic]

section Ru

open Sibilants (Letter lit base Among belongs)

inductive Substitution where | ru | keep (x : Sound)
  deriving DecidableEq

inductive Terminal where | matup | vasu | other
  deriving DecidableEq

structure Vocative where
  ending : Terminal
  register : Register
  vocSingular : Bool
  pada : Bool := true
  last : Sound := .n
  out : Substitution := .ru

/-- The lexical formation is visible after loss of the terminations
and the last member of the cluster. As Kāśikā explains, saṃhitā is a
condition on contacts between different words in what follows. This
is a morphological condition within one word. -/
def call (q : Vocative) :=
  vedic q.register && q.vocSingular && q.pada && q.last == .n &&
  [Terminal.matup,.vasu].contains q.ending && q.out == .ru

def CallSpec (q : Vocative) :=
  Vedic q.register ∧ q.vocSingular = true ∧ q.pada = true ∧ q.last = .n ∧
  (q.ending = .matup ∨ q.ending = .vasu) ∧ q.out = .ru

private def marutvan : Vocative := {ending := .matup,register := .rc,vocSingular := true}

-- coverage: 8.3.1 | exactCall | Substitute tagged ru for the surviving n of a Vedic singular vocative pada in matup or vasu.
-- reading: 8.3.1 | exactCall | Kāśikā after 8.2.23, keeping the van supplement and exceptional bhavat discussion separate. The saṃhitā condition concerns cross-word triggers. | Final affix history, surviving segment, pada and vocative status, Vedic register and proposed substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactCall : RuleExact "8.3.1" call CallSpec := by
  refine ⟨?_,⟨marutvan,by decide⟩,⟨{marutvan with register := .ordinary},by decide⟩⟩
  intro q
  simp [call,CallSpec,vedic_iff,and_assoc]

/-! ## Conditions that introduce ru for 2–4
Here the output is one tagged replacement at the word edge, prior
to changes at the preceding segment. We adopt the ru reading of
5, 6 and 12, as in the examples of 2–4. The separate proposal for
direct s (with its motivation in the later visarga rules) is not
combined with this account. An unchanged option preserves n.
-/
structure Border where
  register : Register := .ordinary
  connected : Bool := true
  pada : Bool := true
  key : String := ""
  last : Sound := .n
  previous : Letter := lit .a
  next : Letter
  following : Option Letter := none
  nextKey : String := ""
  leftFoot : Nat := 0
  rightFoot : Nat := 0
  self : Nat := 0
  copyOf : Option Nat := none
  out : Substitution := .ru

def propose (q : Border) (sym : Sound) (guard : Bool) (both : Bool := false) :=
  q.connected && q.pada && q.last == sym && guard &&
  (q.out == .ru || (both && q.out == .keep q.last))

def AtEdge (q : Border) (sym : Sound) :=
  q.connected = true ∧ q.pada = true ∧ q.last = sym

def EitherN (q : Border) := q.out = .ru ∨ q.out = .keep .n

theorem propose_iff (q : Border) (sym : Sound) (b : Bool) :
    propose q sym b = true ↔ AtEdge q sym ∧ b = true ∧ q.out = .ru := by
  simp [propose,AtEdge,and_assoc]

theorem two_iff (q : Border) (b : Bool) :
    propose q .n b true = true ↔ AtEdge q .n ∧ b = true ∧ EitherN q := by
  by_cases h : q.last = .n <;> simp [propose,AtEdge,EitherN,h,and_assoc]

def sam (q : Border) :=
  propose q .m (q.key == "sam" && q.nextKey == "suṭ" && q.next == lit .s)

def SamSpec (q : Border) :=
  AtEdge q .m ∧ q.key = "sam" ∧ q.nextKey = "suṭ" ∧ q.next = lit .s ∧ q.out = .ru

private def sams : Border :=
  {key := "sam",last := .m,next := lit .s,nextKey := "suṭ"}

-- coverage: 8.3.5 | exactSam | Change final m of sam to ru immediately before the augment suṭ.
-- reading: 8.3.5 | exactSam | Kāśikā's ru analysis, prior to nasal treatment and later s realization. | Lexical owner, pada and continuity, following item's identity and onset, proposed edge replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSam : RuleExact "8.3.5" sam SamSpec := by
  refine ⟨?_,⟨sams,by decide⟩,⟨{sams with nextKey := "sUP"},by decide⟩⟩
  intro q
  simp [sam,SamSpec,propose_iff,and_assoc]

def am (x : Letter) := belongs x .a 7
def aT (x : Letter) := belongs x .a 5
def khay (x : Letter) := belongs x .kh 12
def chav (x : Letter) := belongs x .ch 11

def Am (x : Letter) :=
  Among x (Sibilants.vowels ++ [Sound.h,.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n])
def AtClass (x : Letter) := Among x (Sibilants.vowels ++ [Sound.h,.y,.v,.r])
def Khay (x : Letter) := Among x [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p]
def Chav (x : Letter) := Among x [.ch,.«ṭh»,.th,.c,.«ṭ»,.t]

theorem rangeIff (x : Letter) (sym : Sound) (n : Nat) (xs : List Sound)
    (h : decode sym n = xs) : belongs x sym n = true ↔ Among x xs := by
  unfold belongs Among
  cases base x <;> simp [h]

theorem am_iff (x : Letter) : am x = true ↔ Am x :=
  rangeIff x .a 7 (Sibilants.vowels ++ [Sound.h,.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n]) (by decide)
theorem at_iff (x : Letter) : aT x = true ↔ AtClass x :=
  rangeIff x .a 5 (Sibilants.vowels ++ [Sound.h,.y,.v,.r]) (by decide)
theorem khay_iff (x : Letter) : khay x = true ↔ Khay x :=
  rangeIff x .kh 12 [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p] (by decide)
theorem chav_iff (x : Letter) : chav x = true ↔ Chav x :=
  rangeIff x .ch 11 [.ch,.«ṭh»,.th,.c,.«ṭ»,.t] (by decide)

def AfterAm (q : Border) := ∃ x, q.following = some x ∧ Am x

theorem amNext_iff (q : Border) : q.following.any am = true ↔ AfterAm q := by
  unfold AfterAm
  cases q.following <;> simp [am_iff]

def pum (q : Border) :=
  propose q .m (q.key == "pum" && khay q.next && q.following.any am)

def PumSpec (q : Border) :=
  AtEdge q .m ∧ q.key = "pum" ∧ Khay q.next ∧ AfterAm q ∧ q.out = .ru

private def pumkama : Border :=
  {key := "pum",last := .m,previous := lit .u,next := lit .k,following := some (.plain .aa)}

-- coverage: 8.3.6 | exactPum | Change m of pum to ru before khay followed immediately by am.
-- reading: 8.3.6 | exactPum | Kāśikā's initial ru reading used by 4 before any independent issue of realizing s or visarga. | Lexical owner, final m, contact, next two positions with vowel quantity and proposed substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPum : RuleExact "8.3.6" pum PumSpec := by
  refine ⟨?_,⟨pumkama,by decide⟩,
    ⟨{pumkama with following := some (lit .«ṣ»)},by decide⟩⟩
  intro q
  simp [pum,PumSpec,propose_iff,khay_iff,amNext_iff,and_assoc]

def beforeChav (q : Border) := q.key != "praśān" && chav q.next && q.following.any am
def BeforeChav (q : Border) := q.key ≠ "praśān" ∧ Chav q.next ∧ AfterAm q

theorem before_iff (q : Border) : beforeChav q = true ↔ BeforeChav q := by
  simp [beforeChav,BeforeChav,chav_iff,amNext_iff,and_assoc]

def dental (q : Border) := propose q .n (beforeChav q)
def DentalSpec (q : Border) := AtEdge q .n ∧ BeforeChav q ∧ q.out = .ru

private def bhavan : Border :=
  {key := "bhavān",previous := .plain .aa,next := lit .c,following := some (lit .a)}

-- coverage: 8.3.7 | exactDental | Prescribe ru for pada-final n outside praśān before chav immediately followed by am.
-- reading: 8.3.7 | exactDental | Kāśikā preserves ampara from 6. This positive contribution precedes the option in 8. | Lexical key, word edge and saṃhitā, two following sounds and proposed substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactDental : RuleExact "8.3.7" dental DentalSpec := by
  refine ⟨?_,⟨bhavan,by decide⟩,⟨{bhavan with key := "praśān"},by decide⟩⟩
  intro q
  simp [dental,DentalSpec,propose_iff,before_iff]

def rcChav (q : Border) :=
  propose q .n (q.register == .rc && beforeChav q) true

def RcChavSpec (q : Border) :=
  AtEdge q .n ∧ q.register = .rc ∧ BeforeChav q ∧ EitherN q

private def tasmin : Border :=
  {key := "tasmin",register := .rc,previous := lit .i,next := lit .t,
   following := some (lit .v),out := .keep .n}

-- coverage: 8.3.8 | exactRcChav | In ṛc verses allow ru and unchanged n at the contacts of 7.
-- reading: 8.3.8 | exactRcChav | Kāśikā takes this as an option where 7 would have required the change, retaining its exception. | Text type, lexical owner and current sound contact, proposed word-edge replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactRcChav : RuleExact "8.3.8" rcChav RcChavSpec := by
  refine ⟨?_,⟨tasmin,by decide⟩,⟨{tasmin with register := .yajus},by decide⟩⟩
  intro q
  simp [rcChav,RcChavSpec,two_iff,before_iff,and_assoc]


def longVowel : Letter → Bool
  | .plain x => x.long
  | _ => false

def LongVowel (x : Letter) :=
  x = .plain .aa ∨ x = .plain .ii ∨ x = .plain .uu ∨ x = .plain .rr ∨
  x = lit .e ∨ x = lit .o ∨ x = lit .ai ∨ x = lit .au

theorem long_iff (x : Letter) : longVowel x = true ↔ LongVowel x := by
  have h : decode .e 4 = [.e,.o,.ai,.au] := by decide
  cases x with
  | plain v => cases v <;> simp [longVowel,LongVowel,lit,Phone.long,h]
  | _ => simp [longVowel,LongVowel,lit]

def inFoot (q : Border) := propose q .n (q.register == .rc &&
  longVowel q.previous && aT q.next && q.leftFoot == q.rightFoot) true

def InFootSpec (q : Border) :=
  AtEdge q .n ∧ q.register = .rc ∧ LongVowel q.previous ∧ AtClass q.next ∧
  q.leftFoot = q.rightFoot ∧ EitherN q

private def devan : Border :=
  {key := "devān",previous := .plain .aa,next := lit .a,register := .rc}

-- coverage: 8.3.9 | exactFoot | Allow final n or ru between a long vowel and aṭ inside one ṛc pāda.
-- reading: 8.3.9 | exactFoot | Kāśikā carries the option and ṛc, replacing the earlier chav condition. The two-mora test does not include pluta. | Actual vowel length, text type, verse-foot identities, pada contact and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFoot : RuleExact "8.3.9" inFoot InFootSpec := by
  refine ⟨?_,⟨devan,by decide⟩,⟨{devan with rightFoot := 1},by decide⟩⟩
  intro q
  simp [inFoot,InFootSpec,two_iff,long_iff,at_iff,and_assoc]

def men (q : Border) := propose q .n (q.key == "nṝn" && q.next == lit .p) true
def MenSpec (q : Border) :=
  AtEdge q .n ∧ q.key = "nṝn" ∧ q.next = lit .p ∧ EitherN q

private def nrn : Border := {key := "nṝn",previous := .plain .rr,next := lit .p}

-- coverage: 8.3.10 | exactMen | Permit either n or ru on nṝn directly before p.
-- reading: 8.3.10 | exactMen | Kāśikā's alternative retaining ubhayathā, also the Laghu-Siddhānta-Kaumudī reading. The recitation vowel of pa is immaterial. | Lexical and word-edge analysis, continuity, following sound and proposed substitute. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.10.htm
theorem exactMen : RuleExact "8.3.10" men MenSpec := by
  refine ⟨?_,⟨{nrn with out := .keep .n},by decide⟩,⟨{nrn with next := lit .bh},by decide⟩⟩
  intro q
  simp [men,MenSpec,two_iff,and_assoc]

def svatavan (q : Border) := propose q .n
  (q.key == "svatavān" && q.nextKey == "pāyu" && q.next == lit .p)

def SvatavanSpec (q : Border) :=
  AtEdge q .n ∧ q.key = "svatavān" ∧ q.nextKey = "pāyu" ∧ q.next = lit .p ∧ q.out = .ru

private def payu : Border :=
  {key := "svatavān",previous := .plain .aa,nextKey := "pāyu",next := lit .p,register := .rc}

-- coverage: 8.3.11 | exactSvatavan | Replace the n of svatavān before the word pāyu by ru.
-- reading: 8.3.11 | exactSvatavan | Kāśikā requires the lexical environment, without the optionality of 10. | Analysed word keys through inflection, pada status, contact and candidate replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSvatavan : RuleExact "8.3.11" svatavan SvatavanSpec := by
  refine ⟨?_,⟨payu,by decide⟩,⟨{payu with nextKey := "pāhi"},by decide⟩⟩
  intro q
  simp [svatavan,SvatavanSpec,propose_iff,and_assoc]

def repeated (q : Border) := propose q .n
  (q.key == "kān" && q.nextKey == "kān" && q.next == lit .k && q.copyOf == some q.self)

def RepeatedSpec (q : Border) :=
  AtEdge q .n ∧ q.key = "kān" ∧ q.nextKey = "kān" ∧ q.next = lit .k ∧
  q.copyOf = some q.self ∧ q.out = .ru

private def kan : Border :=
  {key := "kān",previous := .plain .aa,next := lit .k,nextKey := "kān",copyOf := some 0}

-- coverage: 8.3.12 | exactRepeated | Prescribe ru for the final n of kān before its actual āmreḍita copy.
-- reading: 8.3.12 | exactRepeated | Kāśikā's ru account before the later 48 treatment. Mere juxtaposition does not establish repetition. | Both word keys and onset, occurrence and copy link, pada contact and substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactRepeated : RuleExact "8.3.12" repeated RepeatedSpec := by
  refine ⟨?_,⟨kan,by decide⟩,⟨{kan with copyOf := none},by decide⟩⟩
  intro q
  simp [repeated,RepeatedSpec,propose_iff,and_assoc]

/-! ## What happens to the segment preceding this ru
All eight routes are tested again. In particular, no nasal event
arises from retaining n, from 1, or from an unrelated repha.
The replaced sound is preserved except for the nasal feature, and
the independent anusvāra, when inserted, goes between it and ru.
The carrier of 2 and 3 is the segment immediately preceding ru,
and that of 4 includes the possible intervening nasal sign.
-/

def source (q : Border) :=
  q.out == .ru &&
  [sam,pum,dental,rcChav,inFoot,men,svatavan,repeated].any (fun branch => branch q)

def SourceSpec (q : Border) :=
  q.out = .ru ∧ (SamSpec q ∨ PumSpec q ∨ DentalSpec q ∨ RcChavSpec q ∨
    InFootSpec q ∨ MenSpec q ∨ SvatavanSpec q ∨ RepeatedSpec q)

theorem source_iff (q : Border) : source q = true ↔ SourceSpec q := by
  simp [source,SourceSpec,exactSam.iff_spec,exactPum.iff_spec,exactDental.iff_spec,
    exactRcChav.iff_spec,exactFoot.iff_spec,exactMen.iff_spec,exactSvatavan.iff_spec,
    exactRepeated.iff_spec]

structure Nasal where
  border : Border
  nasalized : Bool := false
  out : Letter × Bool

def force (q : Border) := q.previous == .plain .aa && aT q.next
def ForceSpec (q : Border) := q.previous = .plain .aa ∧ AtClass q.next

theorem force_iff (q : Border) : force q = true ↔ ForceSpec q := by
  simp [force,ForceSpec,at_iff]

def nasalChoice (q : Nasal) :=
  source q.border &&
    [true,q.nasalized].any (fun b => q.out == (q.border.previous,b))

def NasalChoiceSpec (q : Nasal) :=
  SourceSpec q.border ∧
  (q.out = (q.border.previous,true) ∨ q.out = (q.border.previous,q.nasalized))

private def nasalOf (q : Border) (b : Bool) : Nasal := {border := q,out := (q.previous,b)}

-- coverage: 8.3.2 | exactNasalChoice | Optionally nasalize the segment immediately preceding ru actually introduced by one of 5–12.
-- reading: 8.3.2 | exactNasalChoice | Kāśikā's joint scope with ru. This is the general proposal before 3 makes one outcome mandatory. | Full contact analysis including actual choice of ru, previous segment, its original nasality and resulting segment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactNasalChoice : RuleExact "8.3.2" nasalChoice NasalChoiceSpec := by
  refine ⟨?_,⟨nasalOf sams true,by decide⟩,⟨nasalOf tasmin true,by decide⟩⟩
  intro q
  simp [nasalChoice,NasalChoiceSpec,source_iff]

def fixedNasal (q : Nasal) :=
  source q.border && force q.border && q.out == (q.border.previous,true)

def FixedNasalSpec (q : Nasal) :=
  SourceSpec q.border ∧ ForceSpec q.border ∧ q.out = (q.border.previous,true)

-- coverage: 8.3.3 | exactFixedNasal | Require nasalization of long ā preceding that ru before aṭ.
-- reading: 8.3.3 | exactFixedNasal | Kāśikā makes the choice mandatory, treating variant anusvāra recitations separately. | Full ru provenance, previous length and next phoneme, nasality and resulting segment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactFixedNasal : RuleExact "8.3.3" fixedNasal FixedNasalSpec := by
  refine ⟨?_,⟨nasalOf devan true,by decide⟩,⟨nasalOf devan false,by decide⟩⟩
  intro q
  simp [fixedNasal,FixedNasalSpec,source_iff,force_iff,and_assoc]

structure Sign where
  choice : Nasal
  out : List Letter

def insertSign (q : Sign) :=
  let c := q.choice
  nasalChoice c && !force c.border && !c.out.2 && q.out == [c.out.1,.anusvara]

def InsertSignSpec (q : Sign) :=
  NasalChoiceSpec q.choice ∧ ¬ ForceSpec q.choice.border ∧ q.choice.out.2 = false ∧
  q.out = [q.choice.out.1,.anusvara]

-- coverage: 8.3.4 | exactSign | After the unnasalized segment on the dental or labial to ru route, insert anusvāra before ru.
-- reading: 8.3.4 | exactSign | Kāśikā takes anunāsikāt as other than nasal. The input choice is rechecked against 2 and the mandatory case of 3 is excluded. | The certified ru site, previous segment and chosen nasality, output span up to but excluding ru. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSign : RuleExact "8.3.4" insertSign InsertSignSpec := by
  refine ⟨?_,⟨⟨nasalOf sams false,[lit .a,.anusvara]⟩,by decide⟩,
    ⟨⟨nasalOf devan false,[.plain .aa,.anusvara]⟩,by decide⟩⟩
  intro q
  have h : force q.choice.border = false ↔ ¬ ForceSpec q.choice.border := by
    rw [← force_iff]
    simp
  simp [insertSign,InsertSignSpec,exactNasalChoice.iff_spec,h,and_assoc]

end Ru


section Visarga

open Sibilants (Contact lit test test_iff Lost erase AfterH changeH varyH Output Same
  changeH_iff varyH_iff)

def reduce (c : Contact) (sym : Sound) (b : Bool) :=
  test c (b && c.x == lit sym && c.y == lit sym) [erase c]

def twinDh (c : Contact) := reduce c .«ḍh» (!c.endPada)
def TwinDhSpec (c : Contact) :=
  c.connected = true ∧ c.endPada = false ∧ c.x = lit .«ḍh» ∧
  c.y = lit .«ḍh» ∧ Lost c

private def double (sym : Sound) : Contact :=
  {x := lit sym,y := lit sym,endPada := false,startPada := false,out := ⟨[],[lit sym]⟩}

-- coverage: 8.3.13 | exactTwinDh | Delete only the first ḍh in internal ḍh plus ḍh.
-- reading: 8.3.13 | exactTwinDh | Kāśikā sees ṣṭutva at this site and takes the first ḍh as nonfinal since final jaś has already applied. | Visible adjacent sounds and boundary status after earlier changes, continuity and proposed two-part output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactTwinDh : RuleExact "8.3.13" twinDh TwinDhSpec := by
  refine ⟨?_,⟨double .«ḍh»,by decide⟩,⟨{double .«ḍh» with endPada := true},by decide⟩⟩
  intro c
  simp [twinDh,TwinDhSpec,reduce,test_iff,erase,Lost,and_assoc]

def twinR (c : Contact) := reduce c .r true
def TwinRSpec (c : Contact) :=
  c.connected = true ∧ c.x = lit .r ∧ c.y = lit .r ∧ Lost c

-- coverage: 8.3.14 | exactTwinR | Delete the first r before another r, both at a word edge and internally.
-- reading: 8.3.14 | exactTwinR | Kāśikā treats the pada heading as descriptive here, allowing internal contacts as well. | Immediately adjacent sounds, continuity and both output portions before vowel lengthening. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactTwinR : RuleExact "8.3.14" twinR TwinRSpec := by
  refine ⟨?_,⟨{double .r with endPada := true,startPada := true},by decide⟩,
    ⟨{double .r with connected := false},by decide⟩⟩
  intro c
  simp [twinR,TwinRSpec,reduce,test_iff,erase,Lost,and_assoc]

/-! ## Vedic visarga
Reuse the contact operations and independent ku and pu before khar
test of Sibilants. The key to the right names the immediately
following unit, which can be a prefix, a fixed verbal form, or an
inflected lexical base, according to the rule. Case is the source of
the actual visarga. Internal compound boundaries with retained
inflection are allowed. The variable usage of 52 is left open. -/

inductive CaseOf where | ablative | genitive | other
  deriving DecidableEq

structure Recital where
  c : Contact
  register : Register := .rc
  first : String
  following : String
  repeatedPart : Bool := false
  origin : CaseOf := .other
  root : String := ""
  above : Bool := false

def VedicContact (q : Recital) := AfterH q.c ∧ Vedic q.register
def EitherS (q : Recital) := Output q.c (lit .s) ∨ Same q.c

def regularS (q : Recital) (b : Bool) :=
  changeH q.c (vedic q.register && b) (lit .s)

def variantS (q : Recital) (b : Bool) :=
  varyH q.c (vedic q.register && b) (lit .s)

theorem regularS_iff (q : Recital) (b : Bool) :
    regularS q b = true ↔ VedicContact q ∧ b = true ∧ Output q.c (lit .s) := by
  simp [regularS,VedicContact,changeH_iff,vedic_iff,and_assoc]

theorem variantS_iff (q : Recital) (b : Bool) :
    variantS q b = true ↔ VedicContact q ∧ b = true ∧ EitherS q := by
  simp [variantS,VedicContact,varyH_iff,vedic_iff,EitherS,and_assoc]

def hymn (q : Recital) :=
  variantS q (q.following != "pra" && !q.repeatedPart)

def HymnSpec (q : Recital) :=
  VedicContact q ∧ q.following ≠ "pra" ∧ q.repeatedPart = false ∧ EitherS q

private def ayas : Recital :=
  {c := Sibilants.propose .visarga (lit .p) (lit .s),first := "ayas",following := "pātra"}

-- coverage: 8.3.49 | exactHymn | Allow s or unchanged Vedic visarga in the ku or pu setting except before pra or a repeated member.
-- reading: 8.3.49 | exactHymn | Kāśikā and Nyāsa cover compounds and noncompounds. The following element can be a preverb within a longer expression. | Register, final visarga before k kh p ph, lexical component, āmreḍita analysis and output contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHymn : RuleExact "8.3.49" hymn HymnSpec := by
  refine ⟨?_,⟨ayas,by decide⟩,⟨{ayas with following := "pra"},by decide⟩⟩
  intro q
  simp [hymn,HymnSpec,variantS_iff,and_assoc]

def beforeKr (q : Recital) := regularS q
  (q.first != "aditi" && q.root == "kṛ" &&
   ["kaḥ","karat","karati","kṛdhi","kṛta"].contains q.following)

def BeforeKrSpec (q : Recital) :=
  VedicContact q ∧ q.first ≠ "aditi" ∧ q.root = "kṛ" ∧
  (q.following = "kaḥ" ∨ q.following = "karat" ∨ q.following = "karati" ∨
   q.following = "kṛdhi" ∨ q.following = "kṛta") ∧ Output q.c (lit .s)

private def visvatas : Recital :=
  {c := Sibilants.propose .visarga (lit .k) (lit .s),first := "viśvatas",
   following := "karat",root := "kṛ"}

-- coverage: 8.3.50 | exactBeforeKr | Require s for Vedic visarga other than that of aditi before the five named kṛ formations.
-- reading: 8.3.50 | exactBeforeKr | Kāśikā and Nyāsa end the optionality here and identify kaḥ as a form of kṛ. Kṛta is the cited stem. | Final contact, preceding lexeme, following formation and its root, Vedic use and output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.50.htm
theorem exactBeforeKr : RuleExact "8.3.50" beforeKr BeforeKrSpec := by
  refine ⟨?_,⟨visvatas,by decide⟩,⟨{visvatas with first := "aditi"},by decide⟩⟩
  intro q
  simp [beforeKr,BeforeKrSpec,regularS_iff,and_assoc]

def pariAbove (q : Recital) := regularS q
  (q.origin == .ablative && q.following == "pari" && q.above)

def PariAboveSpec (q : Recital) :=
  VedicContact q ∧ q.origin = .ablative ∧ q.following = "pari" ∧
  q.above = true ∧ Output q.c (lit .s)

private def divas : Recital :=
  {ayas with first := "div",origin := .ablative,following := "pari",above := true}

-- coverage: 8.3.51 | exactPariAbove | Change Vedic ablative visarga to s before pari in the sense of adhi.
-- reading: 8.3.51 | exactPariAbove | Kāśikā interprets adhi here as above, excluding all-around pari. | Case provenance of visarga, pari identity and sense, register, contact and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPariAbove : RuleExact "8.3.51" pariAbove PariAboveSpec := by
  refine ⟨?_,⟨divas,by decide⟩,⟨{divas with above := false},by decide⟩⟩
  intro q
  simp [pariAbove,PariAboveSpec,regularS_iff,and_assoc]

def seven (q : Recital) := q.origin == .genitive &&
  ["pati","putra","pṛṣṭha","pāra","pada","payas","poṣa"].contains q.following

def SevenSpec (q : Recital) := q.origin = .genitive ∧
  (q.following = "pati" ∨ q.following = "putra" ∨ q.following = "pṛṣṭha" ∨
   q.following = "pāra" ∨ q.following = "pada" ∨ q.following = "payas" ∨ q.following = "poṣa")

theorem seven_iff (q : Recital) : seven q = true ↔ SevenSpec q := by
  simp [seven,SevenSpec]

def genitive (q : Recital) := regularS q (seven q)
def GenitiveSpec (q : Recital) := VedicContact q ∧ SevenSpec q ∧ Output q.c (lit .s)

private def vacas : Recital := {ayas with first := "vāc",origin := .genitive,following := "pati"}

-- coverage: 8.3.53 | exactGenitive | Require s for Vedic genitive visarga before any of seven p-initial lexemes.
-- reading: 8.3.53 | exactGenitive | Kāśikā and Nyāsa drop bahulam from 52, with the narrower iḍā option following in 54. | Case provenance, following lexeme through inflection, Vedic register and contact with result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactGenitive : RuleExact "8.3.53" genitive GenitiveSpec := by
  refine ⟨?_,⟨vacas,by decide⟩,⟨{vacas with origin := .other},by decide⟩⟩
  intro q
  simp [genitive,GenitiveSpec,regularS_iff,seven_iff]

def ida (q : Recital) := variantS q (seven q && q.first == "iḍā")
def IdaSpec (q : Recital) := VedicContact q ∧ SevenSpec q ∧ q.first = "iḍā" ∧ EitherS q

private def idayah : Recital :=
  {vacas with first := "iḍā",c := Sibilants.propose .visarga (lit .p) .visarga}

-- coverage: 8.3.54 | exactIda | Allow both s and retained visarga of genitive iḍā before the same seven lexemes.
-- reading: 8.3.54 | exactIda | Kāśikā permits both outcomes for all seven, distinct from the shorter iḍ of idas pade. | Lexical identity and genitive source, Vedic contact, following member and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactIda : RuleExact "8.3.54" ida IdaSpec := by
  refine ⟨?_,⟨idayah,by decide⟩,⟨{idayah with following := "phala"},by decide⟩⟩
  intro q
  simp [ida,IdaSpec,variantS_iff,seven_iff,and_assoc]

end Visarga


/-! ## What is eligible for ṣ

The operations of Retroflexion edit one visible segment, checking
saṃhitā and nonfinality and preserving both sides of the window.
Where the cause is computed from the left, `before` contains all
immediately preceding material through at least the potential
trigger. For the abhyāsa branch this left portion is precisely the
intervening copy. Its boundary is supplied by the morphology.
-/
open Retroflexion (Site Letter lit Input Result change change_iff block block_iff allow
  allow_iff Both sharp governs Governs governs_iff inEnd InEnd inEnd_iff)

def retro : Site := sharp
def plain : Site := Retroflexion.dental

structure RootForm where
  site : Site := retro
  root : String
  current : List Letter
  position : Nat := 0

def sah (q : RootForm) := change q.site (q.root == "sah" && q.position == 0 &&
  q.current == [lit .s,.simple .aa,lit .«ḍ»])

def SahSpec (q : RootForm) :=
  Input q.site .s ∧ q.root = "sah" ∧ q.position = 0 ∧
  q.current = [lit .s,.simple .aa,lit .«ḍ»] ∧ Result q.site .«ṣ»

private def sadForm : RootForm :=
  {root := "sah",current := [lit .s,.simple .aa,lit .«ḍ»]}

-- coverage: 8.3.56 | exactSah | Change the s of sah in the specific sāḍ shape to ṣ.
-- reading: 8.3.56 | exactSah | Kāśikā excludes both sāh and a mere homophonous formation unrelated to sah. | Root history, full current root shape and index, actual s contact and result before subsequent final devoicing. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSah : RuleExact "8.3.56" sah SahSpec := by
  refine ⟨?_,⟨sadForm,by decide⟩,⟨{sadForm with current := [lit .s,.simple .aa,lit .h]},by decide⟩⟩
  intro q
  simp [sah,SahSpec,change_iff,and_assoc]

structure Source where
  site : Site
  substituted : Bool := false
  inAffix : Bool := false
  root : String := ""
  inRoot : Bool := false

def triggered (q : Source) := governs q.site.before.reverse
def Triggered (q : Source) := Governs q.site.before.reverse

theorem triggered_iff (q : Source) : triggered q = true ↔ Triggered q := by
  simp [triggered,Triggered,governs_iff]

def suffixS (q : Source) :=
  change q.site (triggered q && (q.substituted || q.inAffix))

def SuffixSSpec (q : Source) :=
  Input q.site .s ∧ Triggered q ∧ (q.substituted = true ∨ q.inAffix = true) ∧
  Result q.site .«ṣ»

private def after (xs : List Letter) (result : Sound := .«ṣ») : Site :=
  {before := xs,out := xs ++ [lit result]}

private def agnisu : Source := {site := after [lit .i],inAffix := true}

-- coverage: 8.3.59 | exactSuffixS | Retroflex a substituted s or an affix's s after iṇ or ku, allowing the single interventions of 58.
-- reading: 8.3.59 | exactSuffixS | Kāśikā splits the genitive. The s itself is a substitute or belongs to a suffix. The narrower restrictions are subsequent. | Segment provenance, preceding sounds including num or visarga, actual contact and candidate full window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSuffixS : RuleExact "8.3.59" suffixS SuffixSSpec := by
  refine ⟨?_,⟨agnisu,by decide⟩,⟨{agnisu with site := after [lit .i,.num,lit .s]},by decide⟩⟩
  intro q
  simp [suffixS,SuffixSSpec,change_iff,triggered_iff,and_assoc]

def otherRoot (q : Source) :=
  change q.site (triggered q && q.inRoot && ["śās","vas","ghas"].contains q.root)

def OtherRootSpec (q : Source) :=
  Input q.site .s ∧ Triggered q ∧ q.inRoot = true ∧
  (q.root = "śās" ∨ q.root = "vas" ∨ q.root = "ghas") ∧ Result q.site .«ṣ»

private def usita : Source := {site := after [lit .u],root := "vas",inRoot := true}

-- coverage: 8.3.60 | exactOtherRoot | Extend the same iṇ or ku operation to s belonging to śās, vas or ghas.
-- reading: 8.3.60 | exactOtherRoot | Kāśikā explicitly allows a root s that is neither an affix segment nor itself an ādeśa. | Identification of the root and site within it, visible preceding sounds, target and output window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactOtherRoot : RuleExact "8.3.60" otherRoot OtherRootSpec := by
  refine ⟨?_,⟨usita,by decide⟩,⟨{usita with inRoot := false},by decide⟩⟩
  intro q
  simp [otherRoot,OtherRootSpec,change_iff,triggered_iff,and_assoc]

/-- For san, its actual initial sound is given separately, so
unretroflexed san and unrelated ṣ do not trigger the restriction. -/
structure Desire where
  origin : Source
  afterCopy : Bool := true
  sanInitial : Option Sound := some .«ṣ»
  endsInNi : Bool := false

def fromCopy (q : Desire) :=
  q.origin.substituted && q.afterCopy && inEnd q.origin.site.before &&
  q.sanInitial == some .«ṣ»

def FromCopy (q : Desire) :=
  q.origin.substituted = true ∧ q.afterCopy = true ∧ InEnd q.origin.site.before ∧
  q.sanInitial = some .«ṣ»

theorem fromCopy_iff (q : Desire) : fromCopy q = true ↔ FromCopy q := by
  simp [fromCopy,FromCopy,inEnd_iff,and_assoc]

def restrictDesire (q : Desire) :=
  if q.origin.root == "stu" || q.endsInNi then change q.origin.site (fromCopy q)
  else block q.origin.site (fromCopy q)

def RestrictDesireSpec (q : Desire) :=
  Input q.origin.site .s ∧ FromCopy q ∧
  (((q.origin.root = "stu" ∨ q.endsInNi = true) ∧ Result q.origin.site .«ṣ») ∨
    (q.origin.root ≠ "stu" ∧ q.endsInNi = false ∧ Result q.origin.site .s))

private def sisiksa : Desire :=
  {origin := {site := after [lit .s,lit .i] .s,substituted := true,root := "sic",inRoot := true}}

-- coverage: 8.3.61 | exactRestrictDesire | When san has become ṣ-initial, allow retroflexion of substituted s from a preceding iṇ-ending copy only on stu or a ṇi-final base, otherwise keep s.
-- reading: 8.3.61 | exactRestrictDesire | Kāśikā takes eva as a restriction specifically on the abhyāsa route of 59, before 62, without affecting other sources. | Substitution history, immediately preceding copy sounds, actual initial of san, root and ṇi analysis and proposed window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactRestrictDesire : RuleExact "8.3.61" restrictDesire RestrictDesireSpec := by
  refine ⟨?_,⟨sisiksa,by decide⟩,⟨{sisiksa with sanInitial := some .s},by decide⟩⟩
  intro q
  by_cases h : q.origin.root = "stu" <;> cases k : q.endsInNi <;>
    simp [restrictDesire,RestrictDesireSpec,change_iff,block_iff,fromCopy_iff,h,k]

def keepDesire (q : Desire) :=
  block q.origin.site (fromCopy q && q.endsInNi &&
    ["svid","svad","sah"].contains q.origin.root)

def KeepDesireSpec (q : Desire) :=
  Input q.origin.site .s ∧ FromCopy q ∧ q.endsInNi = true ∧
  (q.origin.root = "svid" ∨ q.origin.root = "svad" ∨ q.origin.root = "sah") ∧
  Result q.origin.site .s

private def sisveda : Desire :=
  {sisiksa with origin := {sisiksa.origin with root := "svid"},endsInNi := true}

-- coverage: 8.3.62 | exactKeepDesire | Force dental s on the three ṇi-final svid, svad and sah derivations at the contact of 61.
-- reading: 8.3.62 | exactKeepDesire | Kāśikā reads the s-for-s instruction as preventing ṣ after the copy with retroflexed san. | Copy and substitution history, ṇi analysis, root identity, actual san onset and retained s output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactKeepDesire : RuleExact "8.3.62" keepDesire KeepDesireSpec := by
  refine ⟨?_,⟨sisveda,by decide⟩,⟨{sisveda with endsInNi := false},by decide⟩⟩
  intro q
  simp [keepDesire,KeepDesireSpec,block_iff,fromCopy_iff,and_assoc]

theorem desireConflict :
    restrictDesire sisveda = false ∧ keepDesire sisveda = true ∧
    suffixS {usita with site := after [.num]} = false ∧ otherRoot usita = true := by decide


/-! ## Named member contacts
The immediate constituents are supplied at the point of composition.
95 tests the retained locative specification and returns its actual
surface form along with the local transformation of the next member.
In 96 the key śami is specifically the shortened stem, not śamī.
For 97 the right key is stha. The supplementary extension to sthā,
sthin and sthṛ is a separate instruction.
-/
open Retroflexion (Pair Joined joined joined_iff)

structure Locative where
  members : Pair
  seventhSingular : Bool
  name : Bool
  firstOut : String

def firm (q : Locative) := change q.members.site
  (joined q.members && q.seventhSingular && q.name && q.members.second == "sthira" &&
    [("go","gavi"),("yudh","yudhi")].contains (q.members.first,q.firstOut))

def FirmSpec (q : Locative) :=
  Input q.members.site .s ∧ Joined q.members ∧ q.seventhSingular = true ∧ q.name = true ∧
  q.members.second = "sthira" ∧
  ((q.members.first = "go" ∧ q.firstOut = "gavi") ∨
    (q.members.first = "yudh" ∧ q.firstOut = "yudhi")) ∧ Result q.members.site .«ṣ»

private def gavisthira : Locative := ⟨{first := "go",second := "sthira"},true,true,"gavi"⟩

-- coverage: 8.3.95 | exactFirm | Require gavi or yudhi with retained locative in the named compounds and retroflex the onset of sthira.
-- reading: 8.3.95 | exactFirm | Kāśikā and Nyāsa on the locative compound in a name, including exceptional retention after go. Further ṣṭutva is separate. | Compound constituents, locative analysis and name use, output first member and focused span of the second. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.95.htm
theorem exactFirm : RuleExact "8.3.95" firm FirmSpec := by
  refine ⟨?_,⟨gavisthira,by decide⟩,⟨{gavisthira with firstOut := "go"},by decide⟩⟩
  intro q
  simp [firm,FirmSpec,change_iff,joined_iff,and_assoc]

def place (q : Pair) := change q.site (joined q && q.second == "sthala" &&
  ["vi","ku","śami","pari"].contains q.first)

def PlaceSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ q.second = "sthala" ∧
  (q.first = "vi" ∨ q.first = "ku" ∨ q.first = "śami" ∨ q.first = "pari") ∧
  Result q.site .«ṣ»

-- coverage: 8.3.96 | exactPlace | Retroflex s of sthala as a compound member after vi, ku, short śami or pari.
-- reading: 8.3.96 | exactPlace | Nyāsa admits nominal and particle readings of vi and ku, and excludes long śamī. | Compound analysis, members through any upstream shortening, contact at the first sound of sthala and proposed window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.96.htm
theorem exactPlace : RuleExact "8.3.96" place PlaceSpec := by
  refine ⟨?_,⟨{first := "śami",second := "sthala"},by decide⟩,
    ⟨{first := "śamī",second := "sthala"},by decide⟩⟩
  intro q
  simp [place,PlaceSpec,change_iff,joined_iff,and_assoc]

def stances : List String :=
  ["amba","āmba","go","bhūmi","savya","apa","dvi","tri","ku","śeku","śaṅku","aṅgu",
   "mañji","puñji","parame","barhis","divi","agni"]

def stand (q : Pair) :=
  change q.site (joined q && q.second == "stha" && stances.contains q.first)

def StandSpec (q : Pair) :=
  Input q.site .s ∧ Joined q ∧ q.second = "stha" ∧ q.first ∈ stances ∧ Result q.site .«ṣ»

-- coverage: 8.3.97 | exactStand | Change the s of stha after any of the eighteen named first members.
-- reading: 8.3.97 | exactStand | Kāśikā enumeration with aṅgu read as one lexical item and with the cited locative forms parame and divi. The separate extension to sthā etc. is excluded. | Adjacent compound members including lexical rather than accidental final strings and the local s contact. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.97.htm
theorem exactStand : RuleExact "8.3.97" stand StandSpec := by
  refine ⟨?_,⟨{first := "aṅgu",second := "stha"},by decide⟩,
    ⟨{first := "div",second := "stha"},by decide⟩⟩
  intro q
  simp [stand,StandSpec,change_iff,joined_iff,and_assoc]

/-- The pre-sandhi parse distinguishes name formation from incidental
description of a king. At this stage viṣvag- still has the g obtained
by jaś, before its later devoicing. For 100 the preceding material
tested for a cause belongs to the immediately prior star name. -/
structure Proper where
  site : Site
  naming : Bool := true
  star : Bool := false

def eContact (q : Proper) :=
  q.naming && q.site.after.head? == some (lit .e) &&
  q.site.before.getLast? != some (lit .g) && governs q.site.before.reverse

def EContactSpec (q : Proper) :=
  q.naming = true ∧ q.site.after.head? = some (lit .e) ∧
  q.site.before.getLast? ≠ some (lit .g) ∧ Governs q.site.before.reverse

theorem eContact_iff (q : Proper) : eContact q = true ↔ EContactSpec q := by
  simp [eContact,EContactSpec,governs_iff,and_assoc]

def nameS (q : Proper) := change q.site (eContact q)
def NameSSpec (q : Proper) :=
  Input q.site .s ∧ EContactSpec q ∧ Result q.site .«ṣ»

private def sena (x : Letter) (result : Sound) : Site :=
  {before := [x],after := [lit .e],out := [x,lit result,lit .e]}

-- coverage: 8.3.99 | exactNameS | Require ṣ of s before e in a name after iṇ or ku other than preceding g.
-- reading: 8.3.99 | exactNameS | Puṣpā gaṇasūtra 183 under 98, aligned with pinned 99, before the star alternative. | Name use, left context including a possible 58 intervention and current final consonant, contact through e and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactNameS : RuleExact "8.3.99" nameS NameSSpec := by
  refine ⟨?_,⟨{site := sena (lit .i) .«ṣ»},by decide⟩,
    ⟨{site := sena (lit .g) .«ṣ»},by decide⟩⟩
  intro q
  simp [nameS,NameSSpec,change_iff,eContact_iff]

def starS (q : Proper) := allow q.site (eContact q && q.star)
def StarSSpec (q : Proper) :=
  Input q.site .s ∧ EContactSpec q ∧ q.star = true ∧ Both q.site

private def rohini : Proper := {site := sena (.simple .ii) .s,star := true}

-- coverage: 8.3.100 | exactStarS | Allow both s and ṣ in the naming environment of 99 when the preceding expression denotes a nakṣatra.
-- reading: 8.3.100 | exactStarS | Puṣpā gaṇasūtra 184 under 98 preserves the e, proper-name and g restrictions. | Preceding lexical denotation and ending sounds, name use, immediately following e and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactStarS : RuleExact "8.3.100" starS StarSSpec := by
  refine ⟨?_,⟨rohini,by decide⟩,⟨{rohini with site := sena (lit .g) .s},by decide⟩⟩
  intro q
  simp [starS,StarSSpec,allow_iff,eContact_iff,and_assoc]


/-! ## Local countermanding rules

A root name under a prohibition follows its s into a reduplicant.
The later s in 118, by contrast, must be in the original root.
‘sunoti’ designates the press root, distinct from ‘suvati’.
A suffix label refers to the grammatical suffix in the derivation,
including where no longer overt. The source of a candidate edit is
independent of the phoneme it targets. In 116, *paryasīṣivat*
can keep its second ṣ from the abhyāsa, even though the preverb's
proposal is barred.

The savanādi branch uses the first Puṣpā Kāśikā enumeration
(including *sāme*). Its keys are individual canonical, pre-sandhi
members of the listed repetitions. Each has one s. The second
enumeration introduced by *kvacit* is a variant.
-/

open Retroflexion (Preverb Gap)

inductive Owner where | radical | copy | affix | other
  deriving DecidableEq

inductive Origin where
  | preverb (key : Preverb) (governor : Nat) (gap : List Gap)
  | reduplication | other
  deriving DecidableEq

structure Attempt where
  site : Site := plain
  part : Owner := .radical
  root : String := ""
  suffix : String := ""
  padaIndex : Nat := 1
  repeated : Option (String × String) := none
  motion : Bool := false
  origin : Origin := .other
  verbId : Nat := 0
  register : Register := .ordinary

def radicalS (q : Attempt) := q.part == .radical || q.part == .copy
def RadicalS (q : Attempt) := q.part = .radical ∨ q.part = .copy

theorem radicalS_iff (q : Attempt) : radicalS q = true ↔ RadicalS q := by
  simp [radicalS,RadicalS]

def savanaKeys : List String :=
  ["savane","sūte","sāme","savanamukhe","kiṃsam","anusavanam","gosanim","aśvasanim"]

def repeatedS (q : Attempt) :=
  q.repeated.any fun (x,y) => x == y && savanaKeys.contains x

def RepeatedS (q : Attempt) :=
  ∃ x ∈ savanaKeys, q.repeated = some (x,x)

theorem repeatedS_iff (q : Attempt) : repeatedS q = true ↔ RepeatedS q := by
  unfold repeatedS RepeatedS
  cases q.repeated with
  | none => simp
  | some pair =>
    obtain ⟨x,y⟩ := pair
    by_cases h : x = y <;> simp [h]

def barR (q : Attempt) := block q.site
  (q.site.after.head? == some (lit .r) ||
    (radicalS q && ["sṛp","sṛj","spṛś","spṛh"].contains q.root) || repeatedS q)

def BarRSpec (q : Attempt) :=
  Input q.site .s ∧ ((∃ xs, q.site.after = lit .r :: xs) ∨
    RadicalS q ∧ (q.root = "sṛp" ∨ q.root = "sṛj" ∨ q.root = "spṛś" ∨ q.root = "spṛh") ∨
    RepeatedS q) ∧ Result q.site .s

-- coverage: 8.3.110 | exactBarR | Keep s before r, in sṛp, sṛj, spṛś or spṛh, or in the eight listed savanādi repetitions.
-- reading: 8.3.110 | exactBarR | Kāśikā first gaṇa reading, including the Vedic exceptions and ordinary prohibitions. | Window through the next letter, root and focused component, canonical members when this s is in a repetition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactBarR : RuleExact "8.3.110" barR BarRSpec := by
  refine ⟨?_,⟨{repeated := some ("savane","savane")},by decide⟩,
    ⟨{repeated := some ("savane","sūte")},by decide⟩⟩
  intro q
  cases h : q.site.after <;>
    simp [barR,BarRSpec,block_iff,radicalS_iff,repeatedS_iff,h,or_assoc]

def initialS (q : Attempt) :=
  block q.site ((q.part == .affix && q.suffix == "sāt") || q.padaIndex == 0)
def InitialSSpec (q : Attempt) :=
  Input q.site .s ∧ ((q.part = .affix ∧ q.suffix = "sāt") ∨ q.padaIndex = 0) ∧
  Result q.site .s

-- coverage: 8.3.111 | exactInitialS | Retain the s of the suffix sāt and any s at the beginning of a pada.
-- reading: 8.3.111 | exactInitialS | Kāśikā on the two limits of 59, before special preverb rules. | Suffix identity, ownership of the focused s and its zero-based position within the pada. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactInitialS : RuleExact "8.3.111" initialS InitialSSpec := by
  refine ⟨?_,⟨{part := .affix,suffix := "sāt"},by decide⟩,
    ⟨{suffix := "sāt"},by decide⟩⟩
  intro q
  simp [initialS,InitialSSpec,block_iff]

def intensive (q : Attempt) :=
  block q.site (radicalS q && q.root == "sic" && q.suffix == "yaṅ")
def IntensiveSpec (q : Attempt) :=
  Input q.site .s ∧ RadicalS q ∧ q.root = "sic" ∧ q.suffix = "yaṅ" ∧ Result q.site .s

-- coverage: 8.3.112 | exactIntensive | Retain s from the root sic before yaṅ, including the prefixed intensive.
-- reading: 8.3.112 | exactIntensive | Kāśikā makes this veto effective even against the preverb rule. | Owner and root history, intensive suffix, focused s and returned window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactIntensive : RuleExact "8.3.112" intensive IntensiveSpec := by
  refine ⟨?_,⟨{root := "sic",suffix := "yaṅ",origin := .preverb .abhi 0 [.copy]},by decide⟩,
    ⟨{root := "sic",suffix := "san"},by decide⟩⟩
  intro q
  simp [intensive,IntensiveSpec,block_iff,radicalS_iff,and_assoc]

def movement (q : Attempt) := block q.site (radicalS q && q.root == "sedh" && q.motion)
def MovementSpec (q : Attempt) :=
  Input q.site .s ∧ RadicalS q ∧ q.root = "sedh" ∧ q.motion = true ∧ Result q.site .s

-- coverage: 8.3.113 | exactMovement | Retain s from sedh in the motion sense.
-- reading: 8.3.113 | exactMovement | Kāśikā includes causing cattle to move and excludes forbidding an action. | Root identity through derivational changes, motion sense, owner of s and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactMovement : RuleExact "8.3.113" movement MovementSpec := by
  refine ⟨?_,⟨{root := "sedh",motion := true},by decide⟩,⟨{root := "sedh"},by decide⟩⟩
  intro q
  simp [movement,MovementSpec,block_iff,radicalS_iff,and_assoc]

structure Stiff where
  site : Site := plain
  preverb : String
  member : String
  indexInMember : Nat := 0

def still (q : Stiff) := block q.site
  (q.indexInMember == 0 && q.member == "stabdha" && ["prati","ni"].contains q.preverb)

def StillSpec (q : Stiff) :=
  Input q.site .s ∧ q.indexInMember = 0 ∧ q.member = "stabdha" ∧
  (q.preverb = "prati" ∨ q.preverb = "ni") ∧ Result q.site .s

-- coverage: 8.3.114 | exactStill | Retain the initial s of stabdha in the two fixed stems pratistabdha and nistabdha.
-- reading: 8.3.114 | exactStill | Kāśikā nipātana against the stambh rule. | Immediate preverb and adjacent complete second stem of the lexical unit, segment index and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactStill : RuleExact "8.3.114" still StillSpec := by
  refine ⟨?_,⟨{preverb := "ni",member := "stabdha"},by decide⟩,
    ⟨{preverb := "pari",member := "stabdha"},by decide⟩⟩
  intro q
  simp [still,StillSpec,block_iff,and_assoc]

def bear (q : RootForm) := block q.site
  (q.root == "sah" && q.position == 0 && q.current == [lit .s,lit .o,lit .«ḍh»])
def BearSpec (q : RootForm) :=
  Input q.site .s ∧ q.root = "sah" ∧ q.position = 0 ∧
  q.current = [lit .s,lit .o,lit .«ḍh»] ∧ Result q.site .s

-- coverage: 8.3.115 | exactBear | Retain s of sah in the exact shape soḍh, including before further suffixes.
-- reading: 8.3.115 | exactBear | Kāśikā excludes unchanged sah, contrasting also with sāḍ in 56. | Root identity, complete current root, position in it and focused edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactBear : RuleExact "8.3.115" bear BearSpec := by
  refine ⟨?_,⟨{sadForm with site := plain,current := [lit .s,lit .o,lit .«ḍh»]},by decide⟩,
    ⟨{sadForm with site := plain},by decide⟩⟩
  intro q
  simp [bear,BearSpec,block_iff,and_assoc]

def byPreverb (q : Attempt) := match q.origin with
  | .preverb _ k _ => k == q.verbId
  | _ => false

def ByPreverb (q : Attempt) :=
  ∃ p g, q.origin = .preverb p q.verbId g

theorem byPreverb_iff (q : Attempt) : byPreverb q = true ↔ ByPreverb q := by
  cases h : q.origin <;> simp [byPreverb,ByPreverb,h]

def aorist (q : Attempt) := block q.site
  (byPreverb q && radicalS q && ["stambh","siv","sah"].contains q.root && q.suffix == "caṅ")
def AoristSpec (q : Attempt) :=
  Input q.site .s ∧ ByPreverb q ∧ RadicalS q ∧
  (q.root = "stambh" ∨ q.root = "siv" ∨ q.root = "sah") ∧
  q.suffix = "caṅ" ∧ Result q.site .s

private def paryasi : Attempt :=
  {root := "siv",suffix := "caṅ",origin := .preverb .pari 0 [.augmentA,.copy]}

-- coverage: 8.3.116 | exactAorist | Block a preverb-based ṣ for stambh, siv or sah in caṅ, leaving a separate copy-based proposal alone.
-- reading: 8.3.116 | exactAorist | Kāśikā including its explicit upasargāt qualification. | Root source of s, suffix and trigger of the particular proposal, with syntactic governor. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactAorist : RuleExact "8.3.116" aorist AoristSpec := by
  refine ⟨?_,⟨paryasi,by decide⟩,
    ⟨{paryasi with origin := .reduplication},by decide⟩⟩
  intro q
  simp [aorist,AoristSpec,block_iff,byPreverb_iff,radicalS_iff,and_assoc]

def press (q : Attempt) := block q.site
  (radicalS q && q.root == "sunoti" && ["sya","san"].contains q.suffix)
def PressSpec (q : Attempt) :=
  Input q.site .s ∧ RadicalS q ∧ q.root = "sunoti" ∧
  (q.suffix = "sya" ∨ q.suffix = "san") ∧ Result q.site .s

-- coverage: 8.3.117 | exactPress | Retain s of sunoti before sya or san, without blocking an s belonging to the suffix itself.
-- reading: 8.3.117 | exactPress | Kāśikā includes lṛṅ and the surviving force of san in the zero-derivative example. | Root identity, derivational suffix even if subsequently lost, ownership and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPress : RuleExact "8.3.117" press PressSpec := by
  refine ⟨?_,⟨{root := "sunoti",suffix := "sya"},by decide⟩,
    ⟨{root := "sunoti",suffix := "sya",part := .affix},by decide⟩⟩
  intro q
  simp [press,PressSpec,block_iff,radicalS_iff,and_assoc]

def laterS (q : Attempt) := block q.site
  (q.part == .radical && q.root == "sad" && q.suffix == "liṭ")
def LaterSSpec (q : Attempt) :=
  Input q.site .s ∧ q.part = .radical ∧ q.root = "sad" ∧ q.suffix = "liṭ" ∧ Result q.site .s

-- coverage: 8.3.118 | exactLaterS | Keep the second s in the reduplicated perfect of sad, distinguishing the copy from the radical.
-- reading: 8.3.118 | exactLaterS | Mahābhāṣya sūtra text as pinned. It discusses svañj as a separate supplement, included in the Kāśikā variant. | Root, liṭ derivation, attribution of the target to the radical or copy in the reduplicated form, output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/8/03/
theorem exactLaterS : RuleExact "8.3.118" laterS LaterSSpec := by
  refine ⟨?_,⟨{root := "sad",suffix := "liṭ"},by decide⟩,
    ⟨{root := "sad",suffix := "liṭ",part := .copy},by decide⟩⟩
  intro q
  simp [laterS,LaterSSpec,block_iff,and_assoc]


/-- A proposal from the given upasarga can be vetoed or left in
force. This does not itself introduce any fresh proposal. The gap
records the actual intervening material from that source to the
locus, in order. -/
def augmented (q : Attempt) :=
  match q.origin with
  | .preverb p k gs =>
      [Preverb.ni,.vi,.abhi].contains p && k == q.verbId && gs == [Gap.augmentA]
  | _ => false

def Augmented (q : Attempt) :=
  ∃ p, q.origin = .preverb p q.verbId [.augmentA] ∧
    (p = .ni ∨ p = .vi ∨ p = .abhi)

theorem augmented_iff (q : Attempt) : augmented q = true ↔ Augmented q := by
  cases h : q.origin <;>
    simp [augmented,Augmented,h,and_assoc,and_left_comm,and_comm]

def optionalBar (q : Attempt) := allow q.site (vedic q.register && augmented q)
def OptionalBarSpec (q : Attempt) :=
  Input q.site .s ∧ Vedic q.register ∧ Augmented q ∧ Both q.site

private def nyasidat : Attempt :=
  {root := "sad",origin := .preverb .ni 0 [.augmentA],register := .rc}

-- coverage: 8.3.119 | exactOptionalBar | In Vedic allow passing or vetoing a proposed ṣ after ni, vi or abhi across aṭ.
-- reading: 8.3.119 | exactOptionalBar | Kāśikā general reading including stu, with neither liṭ nor the root restriction of 118. | Proposed source, actual upasarga and syntactic governor, gap to the s, register and local output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactOptionalBar : RuleExact "8.3.119" optionalBar OptionalBarSpec := by
  refine ⟨?_,⟨nyasidat,by decide⟩,
    ⟨{nyasidat with origin := .preverb .ni 0 [.intervening]},by decide⟩⟩
  intro q
  simp [optionalBar,OptionalBarSpec,allow_iff,vedic_iff,augmented_iff,and_assoc]

example : optionalBar {nyasidat with site := retro,root := "stu"} = true := by decide
example : optionalBar {nyasidat with origin := .preverb .ni 1 [.augmentA]} = false := by decide

/-! ## Pada-final s before t

The Nyāsa recognizes the extension to pada-final s in this series.
See [on tap](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.104.htm)
and [on verse feet](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.105.htm).
These sites therefore require a final s, in contrast with
Retroflexion.change. The local output is ṣt before any later ṣṭutva.
The phonological test is applied after the operations producing s.
A right-hand label identifies the unit beginning at the contact.
-/

inductive NextT where
  | taddhita | tap | yusmad | tatParticle | tatPronoun | tataksus | other
  deriving DecidableEq

structure Edge where
  site : Site
  next : NextT
  tinganta : Bool := false
  leftKey : String := ""
  repeatedHeating : Bool := false
  register : Register := .ordinary
  foot : Option (Nat × Nat) := none

def finalS (q : Edge) (guard : Bool) (permitted : List Sound) :=
  q.site.inSamhita && q.site.padaFinal && q.site.focus == lit .s &&
  q.site.after.head? == some (lit .t) && guard &&
  permitted.any (fun z => q.site.out == q.site.before ++ (lit z :: q.site.after))

def FinalST (q : Edge) :=
  q.site.inSamhita = true ∧ q.site.padaFinal = true ∧ q.site.focus = lit .s ∧
  ∃ xs, q.site.after = lit .t :: xs

theorem finalS_iff (q : Edge) (b : Bool) (zs : List Sound) :
    finalS q b zs = true ↔ FinalST q ∧ b = true ∧ ∃ z ∈ zs, Result q.site z := by
  have hd : q.site.after.head? = some (lit .t) ↔ ∃ xs, q.site.after = lit .t :: xs := by
    cases q.site.after <;> simp
  simp [finalS,FinalST,hd,List.any_eq_true,Result,and_assoc,eq_comm (a := q.site.out)]

theorem finalSharp_iff (q : Edge) (b : Bool) :
    finalS q b [.«ṣ»] = true ↔ FinalST q ∧ b = true ∧ Result q.site .«ṣ» := by
  simp [finalS_iff]

def st (prev : Letter) (z : Sound := .«ṣ») : Site :=
  {before := [prev],after := [lit .t],padaFinal := true,out := [prev,lit z,lit .t]}

def shortIn (rev : List Letter) :=
  rev.head?.any ([lit .i,lit .u,lit .«ṛ»,lit .«ḷ»].contains ·)
def ShortIn (rev : List Letter) :=
  ∃ x xs, rev = x :: xs ∧ (x = lit .i ∨ x = lit .u ∨ x = lit .«ṛ» ∨ x = lit .«ḷ»)

theorem shortIn_iff (rev : List Letter) : shortIn rev = true ↔ ShortIn rev := by
  cases rev <;> simp [shortIn,ShortIn]

def secondaryT (q : Edge) :=
  finalS q (q.next == .taddhita && !q.tinganta && shortIn q.site.before.reverse) [.«ṣ»]
def SecondaryTSpec (q : Edge) :=
  FinalST q ∧ q.next = .taddhita ∧ q.tinganta = false ∧
  ShortIn q.site.before.reverse ∧ Result q.site .«ṣ»

private def sarpis : Edge := {site := st (lit .i),next := .taddhita}

-- coverage: 8.3.101 | exactSecondaryT | Retroflex final s immediately after short iṇ before a t-initial taddhita except on a finite verb.
-- reading: 8.3.101 | exactSecondaryT | Kāśikā reading with the tiṅanta prohibition and inherited iṇ-ku narrowed by hrasva. | Grammatical base and suffix classes, focused pada end with preceding sound, right contact and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactSecondaryT : RuleExact "8.3.101" secondaryT SecondaryTSpec := by
  refine ⟨?_,⟨sarpis,by decide⟩,
    ⟨{sarpis with site := st (lit .u),tinganta := true},by decide⟩⟩
  intro q
  simp [secondaryT,SecondaryTSpec,finalSharp_iff,shortIn_iff,and_assoc]

def heat (q : Edge) := finalS q
  (q.leftKey == "nis" && q.next == .tap && !q.repeatedHeating) [.«ṣ»]
def HeatSpec (q : Edge) :=
  FinalST q ∧ q.leftKey = "nis" ∧ q.next = .tap ∧ q.repeatedHeating = false ∧
  Result q.site .«ṣ»

private def nistap : Edge := {site := st (lit .i),leftKey := "nis",next := .tap}

-- coverage: 8.3.102 | exactHeat | Change the s of nis before t-initial tap when repetition is not intended.
-- reading: 8.3.102 | exactHeat | Kāśikā first explanation including niṣṭhā when repetition, even if factual, is not expressed. | Left lexical identity, neighboring root, intended iteration and the actual s-t contact and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHeat : RuleExact "8.3.102" heat HeatSpec := by
  refine ⟨?_,⟨nistap,by decide⟩,⟨{nistap with repeatedHeating := true},by decide⟩⟩
  intro q
  simp [heat,HeatSpec,finalSharp_iff,and_assoc]

def tWords (q : Edge) :=
  governs q.site.before.reverse &&
  [NextT.yusmad,.tatParticle,.tatPronoun,.tataksus].contains q.next
def TWords (q : Edge) :=
  Governs q.site.before.reverse ∧
  (q.next = .yusmad ∨ q.next = .tatParticle ∨ q.next = .tatPronoun ∨ q.next = .tataksus)

theorem tWords_iff (q : Edge) : tWords q = true ↔ TWords q := by
  simp [tWords,TWords,governs_iff]

def metrical (q : Edge) :=
  finalS q (tWords q && q.foot.any (fun (i,j) => i == j)) [.«ṣ»]
def MetricalSpec (q : Edge) :=
  FinalST q ∧ TWords q ∧ (∃ i, q.foot = some (i,i)) ∧ Result q.site .«ṣ»

private def agnistvam : Edge :=
  {site := st (lit .i),next := .yusmad,foot := some (2,2),register := .rc}

-- coverage: 8.3.103 | exactMetrical | Change final s after iṇ or ku before t-initial yuṣmad, tat or tatakṣus within a metrical foot.
-- reading: 8.3.103 | exactMetrical | Kāśikā with Nyāsa admitting both ṛc and śloka feet and both particle and pronoun tat. | Foot IDs of s and t, absent outside metre, right lexical analysis, sounds and returned window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactMetrical : RuleExact "8.3.103" metrical MetricalSpec := by
  refine ⟨?_,⟨agnistvam,by decide⟩,⟨{agnistvam with foot := some (2,3)},by decide⟩⟩
  intro q
  unfold metrical MetricalSpec
  cases q.foot with
  | none => simp [finalSharp_iff]
  | some p =>
    obtain ⟨i,j⟩ := p
    simp [finalSharp_iff,tWords_iff,and_assoc,eq_comm (a := i) (b := j)]

def yajusT (q : Edge) :=
  finalS q (tWords q && q.register == .yajus) [.«ṣ»,.s]
def YajusTSpec (q : Edge) :=
  FinalST q ∧ TWords q ∧ q.register = .yajus ∧ Both q.site

private def agniste : Edge :=
  {site := st (lit .i) .s,next := .yusmad,register := .yajus}

-- coverage: 8.3.104 | exactYajusT | In Yajus allow s and ṣ after iṇ or ku before the same t-initial words without requiring a shared verse foot.
-- reading: 8.3.104 | exactYajusT | Kāśikā ekeṣām across teachings, keeping the word restriction of 103 but dropping antaḥpādam. | Yajus register, following lexical unit, preceding sounds, s-t boundary and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactYajusT : RuleExact "8.3.104" yajusT YajusTSpec := by
  refine ⟨?_,⟨agniste,by decide⟩,⟨{agniste with next := .other},by decide⟩⟩
  intro q
  simp [yajusT,YajusTSpec,finalS_iff,tWords_iff,Both,and_assoc]

example : yajusT {agniste with site := st (lit .i)} = true := by decide



/-! ## A trigger in the preceding pada

The left context now contains just the end of the preceding pada
and the segment of the next unit up to the target. Preceding pada
includes a prior compound member and, following the Kāśikā on 106,
a separate word. The index counts sounds of the new unit before
this s. The trigger itself must be in the preceding one. Hence,
when the index is one, the single permitted intervener must be the
one sound of this unit before s.

The alternatives in 105–106 are across teachers. This local union
does not assert that both treatments occur within a single recital.
The narrower rule 107 drops ekeṣām and prescribes ṣ.
-/

open Retroflexion (cause Cause cause_iff intervenes Intervenes)

inductive UnitKind where | stuta | stoma | particleSu | verbalSu | other
  deriving DecidableEq

structure Sequence where
  site : Site
  unit : UnitKind := .other
  indexInUnit : Nat := 0
  register : Register

def prior (xs : List Letter) : Nat → Bool
  | 0 => governs xs
  | 1 => xs.head?.any intervenes && xs.tail.head?.any cause
  | _ => false

def Prior (xs : List Letter) (n : Nat) :=
  (∃ x ys, xs = x :: ys ∧ Cause x ∧ n = 0) ∨
    ∃ x y ys, xs = x :: y :: ys ∧ Intervenes x ∧ Cause y ∧ (n = 0 ∨ n = 1)

theorem prior_iff (xs : List Letter) (n : Nat) : prior xs n = true ↔ Prior xs n := by
  match n with
  | 0 => simp [prior,governs_iff,Governs,Prior]
  | 1 =>
    cases xs with
    | nil => simp [prior,Prior]
    | cons x ys =>
      cases ys <;> simp [prior,Prior,cause_iff,intervenes,Intervenes,and_assoc]
  | _ + 2 => simp [prior,Prior]

def connectedVedic (q : Sequence) :=
  vedic q.register && prior q.site.before.reverse q.indexInUnit

def ConnectedVedic (q : Sequence) :=
  Vedic q.register ∧ Prior q.site.before.reverse q.indexInUnit

theorem connectedVedic_iff (q : Sequence) : connectedVedic q = true ↔ ConnectedVedic q := by
  simp [connectedVedic,ConnectedVedic,vedic_iff,prior_iff]

def hymnForms (q : Sequence) := allow q.site
  (connectedVedic q && q.indexInUnit == 0 && [UnitKind.stuta,.stoma].contains q.unit)
def HymnFormsSpec (q : Sequence) :=
  Input q.site .s ∧ ConnectedVedic q ∧ q.indexInUnit = 0 ∧
  (q.unit = .stuta ∨ q.unit = .stoma) ∧ Both q.site

private def gostoma : Sequence := {site := after [lit .o],unit := .stoma,register := .yajus}

-- coverage: 8.3.105 | exactHymnForms | Allow s and ṣ initially in Vedic stuta or stoma after a preceding iṇ or ku trigger.
-- reading: 8.3.105 | exactHymnForms | Kāśikā treats this as a particular case of 106, retaining ekeṣām. | Register, preceding pada ending and interveners, second lexical unit, target position and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactHymnForms : RuleExact "8.3.105" hymnForms HymnFormsSpec := by
  refine ⟨?_,⟨gostoma,by decide⟩,
    ⟨{gostoma with register := .ordinary},by decide⟩⟩
  intro q
  simp [hymnForms,HymnFormsSpec,allow_iff,connectedVedic_iff,and_assoc]

def priorWord (q : Sequence) := allow q.site (connectedVedic q)
def PriorWordSpec (q : Sequence) :=
  Input q.site .s ∧ Vedic q.register ∧ Prior q.site.before.reverse q.indexInUnit ∧ Both q.site

private def trih : Sequence :=
  {site := after [lit .i,.visarga] .s,register := .yajus}

-- coverage: 8.3.106 | exactPriorWord | In Vedic allow both dental and retroflex when a preceding pada supplies the trigger, including across a permitted intervention.
-- reading: 8.3.106 | exactPriorWord | Kāśikā ekeṣām in both compounds and separate words, before further prescriptions and vetoes. | Register, left window including the prior word ending, onset of next unit identified by index, focus and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactPriorWord : RuleExact "8.3.106" priorWord PriorWordSpec := by
  refine ⟨?_,⟨trih,by decide⟩,⟨{trih with indexInUnit := 2},by decide⟩⟩
  intro q
  simp [priorWord,PriorWordSpec,allow_iff,connectedVedic_iff,ConnectedVedic,and_assoc]

def particleSu (q : Sequence) := change q.site
  (connectedVedic q && q.indexInUnit == 0 && q.unit == .particleSu)
def ParticleSuSpec (q : Sequence) :=
  Input q.site .s ∧ ConnectedVedic q ∧ q.indexInUnit = 0 ∧ q.unit = .particleSu ∧
  Result q.site .«ṣ»

private def abhiSu : Sequence :=
  {site := after [.simple .ii],unit := .particleSu,register := .rc}

-- coverage: 8.3.107 | exactParticleSu | Prescribe ṣ for the Vedic particle suñ after a trigger in the preceding pada.
-- reading: 8.3.107 | exactParticleSu | Kāśikā particle reading, excluding the homonymous verbal root and dropping ekeṣām. | Vedic register, phonology at the preceding boundary, particle or other analysis, position and returned edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
theorem exactParticleSu : RuleExact "8.3.107" particleSu ParticleSuSpec := by
  refine ⟨?_,⟨abhiSu,by decide⟩,⟨{abhiSu with unit := .verbalSu},by decide⟩⟩
  intro q
  simp [particleSu,ParticleSuSpec,change_iff,connectedVedic_iff,and_assoc]

example : priorWord {abhiSu with site := after [.simple .ii] .s} = true ∧
    particleSu {abhiSu with site := after [.simple .ii] .s} = false := by decide


end Panini.Certified.SibilantLimits
