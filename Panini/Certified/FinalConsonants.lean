import Panini.RuleExact
import Panini.Batch.B186
import Panini.Batch.B187
import Panini.Batch.B188

/-!
# Final consonants and niṣṭhā

Local readings of Kāśikāvṛtti, Puṣpā transcription ad 8.2. An input
is the visible material at the particular operation. Root identity,
suffix and augment history and word boundaries are prior analyses.
No inference of those boundaries from an unsegmented string is intended.
Results are before subsequent sandhi, including any devoicing,
retroflexion and coalescence. A rule tests its own contribution.
Overlapping grounds for the same deletion do not delete twice.

B186 uses the Śivasūtra sound classes, refined for short versus
nonshort vowels. A protracted vowel is represented by the corresponding
nonshort class. In later sections the equivalent spelling is SLP1 with
one character per segment, including stops and their aspiration.
-/
namespace Panini.Certified.FinalConsonants

open Batch
open B186 (Phone Form Before After SOrigin)

structure Proposal (α β : Type) where
  site : α
  out : β

def test {α β : Type} [DecidableEq β] (choices : α → List β) (q : Proposal α β) :=
  decide (q.out ∈ choices q.site)

theorem test_iff {α β : Type} [DecidableEq β] (choices : α → List β) (q : Proposal α β) :
    test choices q = true ↔ q.out ∈ choices q.site := decide_eq_true_iff

/-! ## The restriction on final cluster loss

An inspection point consists of the last two phones under comparison
and any initial material. Shorter inputs have no cluster to inspect.
The rule is a restriction of 23, so retaining a nonsibilant after r
is a positive outcome of this particular instruction.
-/

structure Cluster where
  initial : Form
  penult : Phone
  last : Phone
  pada : Bool

def restrictR (c : Cluster) : List Form :=
  if c.pada && c.penult == .basic .r && B186.consonant c.last then
    [B186.padaLopa (c.initial ++ [c.penult,c.last])]
  else []

def afterR (q : Proposal Cluster Form) : Prop :=
  let c := q.site
  c.pada = true ∧ c.penult = .basic .r ∧ c.last.base ∈ decode .h 14 ∧
    ((c.last = .basic .s ∧ q.out = c.initial ++ [.basic .r]) ∨
     (c.last ≠ .basic .s ∧ q.out = c.initial ++ [.basic .r,c.last]))

-- coverage: 8.2.24 | exactAfterR | At the end of a pada, delete s from final rs and protect any other final consonant after r from the loss of 23.
-- reading: 8.2.24 | exactAfterR | Kāśikā niyama on the last two members of a visible final cluster | The inspected phones, arbitrary preceding material and pada boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAfterR : RuleExact "8.2.24" (test restrictR) afterR := by
  constructor
  · rintro ⟨⟨xs,r,c,p⟩,w⟩
    simp only [test_iff,restrictR,afterR]
    have hr : B186.consonant (.basic .r) = true := by decide
    split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
    · obtain ⟨⟨rfl,rfl⟩,hc⟩ := h
      have hc' : c.base ∈ decode .h 14 := of_decide_eq_true hc
      by_cases hs : c = .basic .s
      · subst c
        simp [hc', B186.padaLopa,hr,hc]
      · simp [hc',B186.padaLopa,hr,hc,hs]
    · simp [B186.consonant] at h
      simp
      exact fun hp hpr hc => False.elim (h hp hpr hc)
  · exact ⟨⟨⟨[],.basic .r,.basic .s,true⟩,[.basic .r]⟩,rfl⟩
  · exact ⟨⟨⟨[],.basic .r,.basic .j,true⟩,[.basic .r]⟩,rfl⟩

/-! ## Loss of sic

Follow the explicit sic restriction on 25–28. The Bhāṣya
alternative noted at 25 is separate. The position analysed contains s.
The immediately preceding material is the aṅga or the added iṭ, the
following material is an overt affix or the augment īṭ with its
remainder. In particular iṭ is not a short-vowel-final aṅga.
-/

structure Sigmatic where
  left : Before
  source : SOrigin
  right : After

inductive Loss where
  | dh | between | short | augments

def trigger : Loss → Before → After → Bool
  | .dh,_,.suffix x _ => x == .basic .dh
  | .between,.anga _ x,.suffix y _ => B186.jhal x && B186.jhal y
  | .short,.anga _ x,.suffix y _ => B186.short x && B186.jhal y
  | .augments,.it _,.iit _ => true
  | _,_,_ => false

def environment (r : Loss) (l : Before) (a : After) : Prop :=
  match r with
  | .dh => ∃ rest, a = .suffix (.basic .dh) rest
  | .between => ∃ xs x y ys, l = .anga xs x ∧ a = .suffix y ys ∧
        x.base ∈ decode .jh 14 ∧ y.base ∈ decode .jh 14
  | .short => ∃ xs x y ys, l = .anga xs (.basic x) ∧ a = .suffix y ys ∧
        x ∈ decode .a 2 ∧ y.base ∈ decode .jh 14
  | .augments => (∃ xs, l = .it xs) ∧ ∃ ys, a = .iit ys

private theorem trigger_iff (r : Loss) (l : Before) (a : After) :
    trigger r l a = true ↔ environment r l a := by
  cases l with
  | anga xs x =>
    cases r <;> cases a <;> simp [trigger,environment,B186.jhal]
    all_goals cases x <;> simp [B186.short,and_assoc]
  | it xs => cases r <;> cases a <;> simp [trigger,environment]

private theorem neighbor (r : Loss) (l : Before) (a : After) (h : trigger r l a = true) :
    B186.neighbors l a = true := by
  cases r <;> cases l <;> cases a <;> simp [trigger] at h <;>
    simp [B186.neighbors,h]

def dropS (r : Loss) (b : Sigmatic) : List Form :=
  if b.source == .sic && trigger r b.left b.right then
    [B186.realizeS b.left b.source b.right]
  else []

def lossSpec (r : Loss) (q : Proposal Sigmatic Form) : Prop :=
  q.site.source = .sic ∧ environment r q.site.left q.site.right ∧
    q.out = q.site.left.sounds ++ q.site.right.sounds

theorem loss_iff (r : Loss) (q : Proposal Sigmatic Form) :
    test (dropS r) q = true ↔ lossSpec r q := by
  rw [test_iff,dropS,lossSpec,← trigger_iff]
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · have e := (B186.erased_iff _ _ _).mpr ⟨h.1,neighbor r _ _ h.2⟩
    rw [e]
    simp [h.1,h.2]
  · rw [← and_assoc]
    simp [h]


-- coverage: 8.2.25 | exactDh | Delete the s of sic before a dh-initial affix, preserving both surrounding strings.
-- reading: 8.2.25 | exactDh | Kāśikā sic-specific reading, independent of the preceding aṅga sound or iṭ | Morphological origin of the visible s and an analysed affix junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDh : RuleExact "8.2.25" (test (dropS .dh)) (lossSpec .dh) := by
  exact ⟨loss_iff .dh,
    ⟨⟨⟨.it [],.sic,.suffix (.basic .dh) []⟩,[.basic .i,.basic .dh]⟩,rfl⟩,
    ⟨⟨⟨.it [],.other,.suffix (.basic .dh) []⟩,[.basic .i,.basic .dh]⟩,rfl⟩⟩

-- coverage: 8.2.26 | exactBetween | Delete sic s between two jhal sounds.
-- reading: 8.2.26 | exactBetween | Kāśikā excludes unrelated s even with the same phonetic neighbors | Morphological origin and immediately adjoining sounds at the affix junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactBetween : RuleExact "8.2.26" (test (dropS .between)) (lossSpec .between) := by
  exact ⟨loss_iff .between,
    ⟨⟨⟨.anga [] (.basic .d),.sic,.suffix (.basic .t) []⟩,[.basic .d,.basic .t]⟩,rfl⟩,
    ⟨⟨⟨.anga [] (.basic .m),.sic,.suffix (.basic .t) []⟩,[.basic .m,.basic .t]⟩,rfl⟩⟩

-- coverage: 8.2.27 | exactShort | Delete sic s between a short-vowel-final aṅga and jhal.
-- reading: 8.2.27 | exactShort | Kāśikā requires the short vowel to belong to the aṅga, excluding iṭ | Suffix history and aṅga boundaries with vowel length | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactShort : RuleExact "8.2.27" (test (dropS .short)) (lossSpec .short) := by
  exact ⟨loss_iff .short,
    ⟨⟨⟨.anga [] (.basic .i),.sic,.suffix (.basic .t) []⟩,[.basic .i,.basic .t]⟩,rfl⟩,
    ⟨⟨⟨.it [],.sic,.suffix (.basic .t) []⟩,[.basic .i,.basic .t]⟩,rfl⟩⟩

-- coverage: 8.2.28 | exactAugments | Delete sic s between the two augments iṭ and īṭ.
-- reading: 8.2.28 | exactAugments | Kāśikā requires the two augment identities, with the adjacent vowels retained before coalescence | Morphological origin of the s and of each adjoining vowel | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAugments : RuleExact "8.2.28" (test (dropS .augments)) (lossSpec .augments) := by
  exact ⟨loss_iff .augments,
    ⟨⟨⟨.it [],.sic,.iit []⟩,[.basic .i,.«ī»]⟩,rfl⟩,
    ⟨⟨⟨.it [],.sic,.suffix .«ī» []⟩,[.basic .i,.«ī»]⟩,rfl⟩⟩


/-! ## The five h decisions

Use the second explanation of 32, the initial in the root's upadeśa.
The key identifies the root bearing this h, independently of
inflection, prefixes, a preceding reduplicative syllable and any
secondary formation. None covers h without such a root. In particular
a denominal's longer base beginning with d does not confer a d-initial
root on the h of lih. The key Ah means āh substituted for brū.
The keys snuh and snih are the normalized ṣṇuh and ṣṇih.

The output is the entire segment string at the junction. A following
jhal and a pada boundary are distinct. Only the former licenses 35.
The Sanskrit Documents Kāśikā at 35 reads thakāra consistently with
the sūtra, āttha and the exclusion of 40. We follow that reading over
the erroneous dhakāra in the Puṣpā gloss. The separate Vedic hṛ/grah
supplement is outside the five sūtras.
-/

open B187 (Joint Sounds)

structure Site where
  x : Joint
  root : Option String := none
  padanta : Bool := false

def rewriteAt (x : Joint) (c : Char) : Sounds :=
  ({x with last := c} : Joint).sounds

def jhalAfter (s : Site) : Prop :=
  ∃ c xs, s.x.right = c :: xs ∧ c ∈ "kKgGcCjJwWqQtTdDpPbBSzsh".toList

theorem following (s : Site) : B187.nextJhal s.x.right = true ↔ jhalAfter s := by
  unfold jhalAfter
  cases s.x.right <;> simp [B187.nextJhal,B187.jhal]

inductive HRule where
  | ordinary | fromD | choice | nah | ah
  deriving DecidableEq

def signatureH : HRule → List Char
  | .ordinary => ['Q']
  | .fromD => ['G']
  | .choice => ['G','Q']
  | .nah => ['D']
  | .ah => ['T']

/-- Identify the issuing rule by its full set of alternatives. The
optional pair is distinct from either singleton, even when its d-initial
root could also have met the general d condition. -/
def hActions (r : HRule) (s : Site) : List Sounds :=
  let ys := B187.hFinal {root := s.root} s.x.right
  if s.x.last == 'h' && (s.padanta || B187.nextJhal s.x.right) &&
      ys == signatureH r then ys.map (rewriteAt s.x) else []

def optionalRoot (k : Option String) : Prop :=
  k = some "druh" ∨ k = some "muh" ∨ k = some "snuh" ∨ k = some "snih"

def startsD (k : Option String) : Prop :=
  ∃ key rest, k = some key ∧ key.toList = 'd' :: rest

def sourceH (r : HRule) (k : Option String) (jh : Bool) : Prop :=
  match r with
  | .ordinary => ¬optionalRoot k ∧ k ≠ some "nah" ∧
      ¬(k = some "Ah" ∧ jh = true) ∧ ¬startsD k
  | .fromD => ¬optionalRoot k ∧ startsD k
  | .choice => optionalRoot k
  | .nah => k = some "nah"
  | .ah => k = some "Ah" ∧ jh = true

private theorem starts_iff (key : String) :
    startsD (some key) ↔ key.toList.head? = some 'd' := by
  simp [startsD]
  cases key.data <;> simp

private theorem issuing (r : HRule) (k : Option String) (xs : Sounds) :
    B187.hFinal {root := k} xs = signatureH r ↔ sourceH r k (B187.nextJhal xs) := by
  cases k with
  | none => cases r <;> simp [B187.hFinal,signatureH,sourceH,optionalRoot,startsD]
  | some key =>
    have ho : B187.optionalH key = true ↔ optionalRoot (some key) := by
      simp [B187.optionalH,optionalRoot]
    by_cases op : B187.optionalH key = true
    · have h := ho.mp op
      have ne : key ≠ "nah" ∧ key ≠ "Ah" := by
        simp only [optionalRoot,Option.some.injEq] at h
        rcases h with rfl | rfl | rfl | rfl <;> decide
      cases r <;> simp [B187.hFinal,op,signatureH,sourceH,h,ne.1,ne.2]
    · have h := mt ho.mpr op
      by_cases hn : key = "nah"
      · subst key; cases r <;> simp [B187.hFinal,op,signatureH,sourceH,h,starts_iff]
      by_cases ha : key = "Ah"
      · subst key
        cases e : B187.nextJhal xs <;> cases r <;>
          simp [B187.hFinal,op,signatureH,sourceH,h,starts_iff,e]
      cases r <;> by_cases hd : key.data.head? = some 'd' <;>
        simp [B187.hFinal,op,signatureH,sourceH,h,hn,ha,starts_iff,hd]

def hSpec (r : HRule) (q : Proposal Site Sounds) : Prop :=
  let s := q.site
  s.x.last = 'h' ∧ (s.padanta = true ∨ jhalAfter s) ∧
  sourceH r s.root (B187.nextJhal s.x.right) ∧
    match r with
    | .ordinary => q.out = s.x.lead ++ 'Q' :: s.x.right
    | .fromD => q.out = s.x.lead ++ 'G' :: s.x.right
    | .choice => q.out = s.x.lead ++ 'G' :: s.x.right ∨
                 q.out = s.x.lead ++ 'Q' :: s.x.right
    | .nah => q.out = s.x.lead ++ 'D' :: s.x.right
    | .ah => q.out = s.x.lead ++ 'T' :: s.x.right

theorem h_iff (r : HRule) (q : Proposal Site Sounds) :
    test (hActions r) q = true ↔ hSpec r q := by
  simp only [test_iff,hActions,hSpec]
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,following] at h
  · rw [h.2]
    have hs := (issuing r q.site.root q.site.x.right).mp h.2
    cases r <;> simp [h.1.1,h.1.2,hs,signatureH,rewriteAt,Joint.sounds]
  · rw [issuing] at h
    simp only [← and_assoc] at h ⊢
    simp [h]


-- coverage: 8.2.31 | exactH | Default ḍh for h before jhal or at a pada end, outside the more specific decisions of 32–35.
-- reading: 8.2.31 | exactH | Kāśikā residual decision after partitioning the exceptions, including the two outcomes of 33 | Visible joint, lexical affiliation of h and explicit pada boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactH : RuleExact "8.2.31" (test (hActions .ordinary)) (hSpec .ordinary) := by
  exact ⟨h_iff .ordinary,
    ⟨⟨⟨⟨['l','i'],'h',['t']⟩,some "lih",false⟩,['l','i','Q','t']⟩,rfl⟩,
    ⟨⟨⟨⟨['d','u'],'h',['t']⟩,some "duh",false⟩,['d','u','Q','t']⟩,rfl⟩⟩

-- coverage: 8.2.32 | exactFromD | Replace h with gh before jhal or finally in a pada when the root begins with d, reserving optional druh for 33.
-- reading: 8.2.32 | exactFromD | Kāśikā second analysis, the initial d belongs to the root in upadeśa | Root citation without markers, visible material and pada end | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactFromD : RuleExact "8.2.32" (test (hActions .fromD)) (hSpec .fromD) := by
  exact ⟨h_iff .fromD,
    ⟨⟨⟨⟨['d','u'],'h',[]⟩,some "duh",true⟩,['d','u','G']⟩,rfl⟩,
    ⟨⟨⟨⟨['d','r','u'],'h',[]⟩,some "druh",true⟩,['d','r','u','G']⟩,rfl⟩⟩

-- coverage: 8.2.33 | exactChoice | Both gh and ḍh for the h of druh, muh, snuh and snih before jhal or finally in a pada.
-- reading: 8.2.33 | exactChoice | Kāśikā allows the same two outcomes in all four cases despite the d initial of druh | Normalized root key, visible joint and pada boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactChoice : RuleExact "8.2.33" (test (hActions .choice)) (hSpec .choice) := by
  exact ⟨h_iff .choice,
    ⟨⟨⟨⟨['d','r','u'],'h',[]⟩,some "druh",true⟩,['d','r','u','Q']⟩,rfl⟩,
    ⟨⟨⟨⟨['d','r','u'],'h',[]⟩,some "druh",false⟩,['d','r','u','G']⟩,rfl⟩⟩

-- coverage: 8.2.34 | exactNah | Replace the h of nah with dh before jhal or finally in a pada.
-- reading: 8.2.34 | exactNah | Kāśikā exception taking precedence over ḍh in both environments | Normalized root key, joint and pada boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactNah : RuleExact "8.2.34" (test (hActions .nah)) (hSpec .nah) := by
  exact ⟨h_iff .nah,
    ⟨⟨⟨⟨['n','a'],'h',['t','a']⟩,some "nah",false⟩,['n','a','D','t','a']⟩,rfl⟩,
    ⟨⟨⟨⟨['n','a'],'h',['t','a']⟩,some "nah",false⟩,['n','a','Q','t','a']⟩,rfl⟩⟩

-- coverage: 8.2.35 | exactAh | Replace h in the āh substitute with th only before jhal.
-- reading: 8.2.35 | exactAh | Kāśikā thakāra reading with the jhal condition retained, excluding mere pada end | Identity of āh and adjoining material | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.35.htm
theorem exactAh : RuleExact "8.2.35" (test (hActions .ah)) (hSpec .ah) := by
  exact ⟨h_iff .ah,
    ⟨⟨⟨⟨['A'],'h',['T','a']⟩,some "Ah",false⟩,['A','T','T','a']⟩,rfl⟩,
    ⟨⟨⟨⟨['A'],'h',[]⟩,some "Ah",true⟩,['A','T']⟩,rfl⟩⟩

/-! ## Adjacent changes

The transferred B187 functions are total, with the unchanged joint
as fallback. A licensed substitution here must actually change it.
For 40, DA denotes only dadhāti, including its reduplicated stem.
-/

def changed (x y : Joint) : List Joint := if y = x then [] else [y]

theorem changed_iff (x y z : Joint) : z ∈ changed x y ↔ y ≠ x ∧ z = y := by
  by_cases h : y = x <;> simp [changed,h]

def dentalActions (s : Site) : List Joint :=
  changed s.x (B187.dentalDh {root := s.root} s.x)

def dentalSpec (q : Proposal Site Joint) : Prop :=
  let s := q.site
  s.x.last ∈ "JBGQD".toList ∧ s.root ≠ some "DA" ∧
    ∃ c xs, s.x.right = c :: xs ∧ (c = 't' ∨ c = 'T') ∧
      q.out = ⟨s.x.lead, s.x.last, 'D' :: xs⟩

-- coverage: 8.2.40 | exactDental | Substitute dh for the following t or th after any jhaṣ except where the root is dadhāti.
-- reading: 8.2.40 | exactDental | Kāśikā exclusion of dadhāti, both dental triggers, preserving the rest of the junction | Visible joint and lexical root identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDental : RuleExact "8.2.40" (test dentalActions) dentalSpec := by
  constructor
  · rintro ⟨⟨⟨ys,c,_ | ⟨d,xs⟩⟩,root,p⟩,out⟩
    · simp [test_iff,dentalActions,changed_iff,B187.dentalDh,B187.dental,dentalSpec]
    · by_cases hc : B187.jhas c = true
      · by_cases hr : root = some "DA"
        · simp [test_iff,dentalActions,changed_iff,B187.dentalDh,hr,dentalSpec]
        by_cases ht : d = 't' ∨ d = 'T'
        · rcases ht with rfl | rfl <;>
            simp [test_iff,dentalActions,changed_iff,B187.dentalDh,B187.dental,hc,hr,dentalSpec,
              and_assoc] <;> intro _ <;> simpa [B187.jhas] using hc
        · simp [test_iff,dentalActions,changed_iff,B187.dentalDh,B187.dental,hc,hr,dentalSpec,ht,and_assoc]
      · simp [test_iff,dentalActions,changed_iff,B187.dentalDh,hc,dentalSpec,
          and_assoc]
        simp [B187.jhas] at hc
        simp [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2]
  · exact ⟨⟨⟨⟨['l','a'],'B',['t','a']⟩,some "laB",false⟩,⟨['l','a'],'B',['D','a']⟩⟩,rfl⟩
  · exact ⟨⟨⟨⟨['D','a'],'D',['t','a']⟩,some "DA",false⟩,⟨['D','a'],'D',['D','a']⟩⟩,rfl⟩

def kActions (x : Joint) := changed x (B187.beforeS x)

def kSpec (q : Proposal Joint Joint) : Prop :=
  (q.site.last = 'z' ∨ q.site.last = 'Q') ∧
    ∃ tail, q.site.right = 's' :: tail ∧ q.out = ⟨q.site.lead,'k','s' :: tail⟩

-- coverage: 8.2.41 | exactBeforeS | Replace ṣ or ḍh with k before s.
-- reading: 8.2.41 | exactBeforeS | Kāśikā requires direct contact with s, irrespective of the origin of ṣ or ḍh | Visible joint after preceding changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactBeforeS : RuleExact "8.2.41" (test kActions) kSpec := by
  constructor
  · rintro ⟨⟨ys,c,_ | ⟨d,xs⟩⟩,out⟩
    · simp [test_iff,kActions,changed_iff,B187.beforeS,kSpec]
    · simp [test_iff,kActions,changed_iff,B187.beforeS,kSpec]
      split <;> rename_i h
      · obtain ⟨hc,rfl⟩ := h
        rcases hc with rfl | rfl <;> simp
      · simp [h,← and_assoc]
        exact fun hc hd => False.elim (h ⟨hc,hd⟩)
  · exact ⟨⟨⟨['l','e'],'Q',['s']⟩,⟨['l','e'],'k',['s']⟩⟩,rfl⟩
  · exact ⟨⟨⟨['l','e'],'Q',['D']⟩,⟨['l','e'],'k',['D']⟩⟩,rfl⟩


/-! ## Niṣṭhā at the root boundary

The local object is a *root with suffix*, after other stem changes
and before later tripādī changes. The right hand material is computed
from the affix. Its first t must actually follow the root, so an iṭ
or any other intervening material blocks the contact. The third
ending class can stand for any non-niṣṭhā, even homophonous t.
Prefixes are identified morphologically, nearest last. Their
phonological forms are outside the edited span.

A key is the normalized SLP1 dictionary identity, not the surface
spelling. For example pac can surface as pak, mUrC as mUr, styE
as stI. Homonyms of vid are distinguished as vid.vicAra (inquiry),
vid.lABa (obtainment) and other distinct keys. Other specific keys
denote the corresponding cited roots, e.g. vA is vā gatigandhanayoḥ.
Markers include inherited markers, in particular the class assignment
of o for the roots from sūṅ. All features are supplied on the same
analysis. A tactile quality counts even if subordinate, not merely
a disease called pratiśīna. A source means an actual apādāna role.
The bearer of the event of cessation is distinct from its instrument.
A fragment can be described as split, but then the action is in view.

Each relation concerns what that sūtra prescribes locally. In
particular the general conditions in 42–43 are computed before
specific options and prohibitions, as in the discussion of 56–57.
The prohibition in 57 is represented by keeping t. The lexical
uses of 58–59 with kta keep t as well. At this stage written dt
awaits further processing to tt and n has yet to undergo ṇatva.
-/

inductive Feature where
  | tactile | disease | source | aimingToWin | windBearer | windInstrument
  | wealth | recognized | fragment | splitting
  deriving DecidableEq

structure Frame where
  key : String
  lead : Sounds
  last : Char
  ending : B187.Ending := .kta
  intervening : Sounds := []
  preverbs : List String := []
  markers : Sounds := []
  meanings : List Feature := []

inductive NRule where
  | contact | cluster | oMarker | kshi | shyai | anc | div | va
  | shush | pac | kshai | styai | optional | block | vitta | bhitta

/-- For an ā-final root the two initial consonants and any yaṇ
necessarily lie before that last vowel. Prefix sounds do not count. -/
def clusterStart : Sounds → Bool
  | c :: d :: _ => B187.consonant c && B187.consonant d
  | _ => false

def clusterProp (xs : Sounds) : Prop :=
  (∃ c d rest, xs = c :: d :: rest ∧ B187.consonant c = true ∧ B187.consonant d = true) ∧
   ∃ glide ∈ xs, glide = 'y' ∨ glide = 'r' ∨ glide = 'l' ∨ glide = 'v'

theorem cluster_iff (xs : Sounds) :
    (clusterStart xs && xs.any B187.yan) = true ↔ clusterProp xs := by
  rw [Bool.and_eq_true,List.any_eq_true]
  unfold clusterProp
  have eq : clusterStart xs = true ↔
      ∃ c d rest, xs = c :: d :: rest ∧ B187.consonant c = true ∧ B187.consonant d = true := by
    rcases xs with _ | ⟨c,_ | ⟨d,rest⟩⟩ <;> simp [clusterStart,and_assoc]
  rw [eq]
  simp [B187.yan]

/-- Compute the possible suffix heads at a direct niṣṭhā contact.
The alternatives for 54 and 56 are produced together. -/
def heads (s : Frame) : NRule → List Char
  | .contact => if s.last == 'r' || s.last == 'd' then ['n'] else []
  | .cluster =>
    if s.last == 'A' && (clusterStart s.lead && s.lead.any B187.yan) then ['n'] else []
  | .oMarker => if s.markers.contains 'o' then ['n'] else []
  | .kshi => if s.key == "kzi" && s.last == 'I' then ['n'] else []
  | .shyai => if s.key == "SyE" && !s.meanings.contains .tactile then ['n'] else []
  | .anc => if s.key == "aYc" && !s.meanings.contains .source then ['n'] else []
  | .div => if s.key == "div" && !s.meanings.contains .aimingToWin then ['n'] else []
  | .va =>
    if s.preverbs.getLast? == some "nis" && s.key == "vA" &&
        !s.meanings.contains .windBearer then ['n'] else []
  | .shush => if s.key == "Suz" then ['k'] else []
  | .pac => if s.key == "pac" then ['v'] else []
  | .kshai => if s.key == "kzE" then ['m'] else []
  | .styai =>
    if s.preverbs.getLast? == some "pra" && s.key == "styE" then ['m','t'] else []
  | .optional =>
    if ["nud","vid.vicAra","und","trA","GrA","hrI"].contains s.key then ['n','t'] else []
  | .block => if ["DyA","KyA","pF","mUrC","mad"].contains s.key then ['t'] else []
  | .vitta =>
    if decide (s.ending = .kta) && s.key == "vid.lABa" &&
       (s.meanings.contains .wealth || s.meanings.contains .recognized) then ['t'] else []
  | .bhitta =>
    if decide (s.ending = .kta) && s.key == "Bid" && s.meanings.contains .fragment &&
       !s.meanings.contains .splitting then ['t'] else []

/-- Relational condition on the analysis and proposed suffix head.
Here the immediately preceding preverb is specified by factorization. -/
def authorized (s : Frame) (c : Char) : NRule → Prop
  | .contact => (s.last = 'r' ∨ s.last = 'd') ∧ c = 'n'
  | .cluster => s.last = 'A' ∧ clusterProp s.lead ∧ c = 'n'
  | .oMarker => 'o' ∈ s.markers ∧ c = 'n'
  | .kshi => s.key = "kzi" ∧ s.last = 'I' ∧ c = 'n'
  | .shyai => s.key = "SyE" ∧ .tactile ∉ s.meanings ∧ c = 'n'
  | .anc => s.key = "aYc" ∧ .source ∉ s.meanings ∧ c = 'n'
  | .div => s.key = "div" ∧ .aimingToWin ∉ s.meanings ∧ c = 'n'
  | .va => (∃ ps, s.preverbs = ps ++ ["nis"]) ∧ s.key = "vA" ∧
      .windBearer ∉ s.meanings ∧ c = 'n'
  | .shush => s.key = "Suz" ∧ c = 'k'
  | .pac => s.key = "pac" ∧ c = 'v'
  | .kshai => s.key = "kzE" ∧ c = 'm'
  | .styai => (∃ ps, s.preverbs = ps ++ ["pra"]) ∧ s.key = "styE" ∧ (c = 'm' ∨ c = 't')
  | .optional =>
    (s.key = "nud" ∨ s.key = "vid.vicAra" ∨ s.key = "und" ∨ s.key = "trA" ∨
      s.key = "GrA" ∨ s.key = "hrI") ∧ (c = 'n' ∨ c = 't')
  | .block => (s.key = "DyA" ∨ s.key = "KyA" ∨ s.key = "pF" ∨
      s.key = "mUrC" ∨ s.key = "mad") ∧ c = 't'
  | .vitta => s.ending = .kta ∧ s.key = "vid.lABa" ∧
      (.wealth ∈ s.meanings ∨ .recognized ∈ s.meanings) ∧ c = 't'
  | .bhitta => s.ending = .kta ∧ s.key = "Bid" ∧ .fragment ∈ s.meanings ∧
      .splitting ∉ s.meanings ∧ c = 't'

theorem heads_iff (s : Frame) (c : Char) (r : NRule) :
    c ∈ heads s r ↔ authorized s c r := by
  have cl := cluster_iff s.lead
  rw [Bool.and_eq_true] at cl
  cases r <;>
    simp [heads,authorized,List.mem_ite_nil_right,List.getLast?_eq_some_iff,← cl,and_assoc]

/-- Keep the whole root, changing only d to n in a nasal contact.
Suffix tails use B188's pre-inflectional conventions. -/
def realize (s : Frame) (suffix : B188.Nistha) (head : Char) : Sounds :=
  let y := if head == 'n' && s.last == 'd' then 'n' else s.last
  s.lead ++ y :: head :: suffix.tail.toList

def operations (r : NRule) (s : Frame) : List Sounds :=
  if s.intervening.isEmpty then
    match s.ending with
    | .kta => (heads s r).map (realize s .kta)
    | .ktavatu => (heads s r).map (realize s .ktavatu)
    | .other => []
  else []

def contactForm (s : Frame) (out : Sounds) (c : Char) (tail : Sounds) : Prop :=
  (s.last = 'd' ∧ c = 'n' ∧ out = s.lead ++ 'n' :: 'n' :: tail) ∨
  ((s.last ≠ 'd' ∨ c ≠ 'n') ∧ out = s.lead ++ s.last :: c :: tail)

def prescription (r : NRule) (q : Proposal Frame Sounds) : Prop :=
  q.site.intervening = [] ∧
    ∃ c, authorized q.site c r ∧
      ((q.site.ending = .kta ∧ contactForm q.site q.out c ['a']) ∨
       (q.site.ending = .ktavatu ∧ contactForm q.site q.out c ['a','v','a','t']))

theorem contact_iff (s : Frame) (e : B188.Nistha) (c : Char) (w : Sounds) :
    realize s e c = w ↔ contactForm s w c e.tail.toList := by
  rw [eq_comm]
  by_cases hd : s.last = 'd' <;> by_cases hn : c = 'n' <;>
    simp [realize,contactForm,hd,hn]

theorem prescription_iff (r : NRule) (q : Proposal Frame Sounds) :
    test (operations r) q = true ↔ prescription r q := by
  rw [test_iff,operations,prescription]
  by_cases h : q.site.intervening = []
  · cases e : q.site.ending <;> simp [h,List.mem_map,heads_iff,contact_iff,B188.Nistha.tail]
  · simp [h]


-- coverage: 8.2.42 | exactContact | After r or d change the t of kta and ktavatu to n, changing preceding d to n as well.
-- reading: 8.2.42 | exactContact | Kāśikā general prescription before specific overrides, consonantal r only, direct contact excludes iṭ | Actual root boundary and suffix with any insertions before it | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactContact : RuleExact "8.2.42" (test (operations .contact)) (prescription .contact) := by
  exact ⟨prescription_iff .contact,
    ⟨⟨{key := "Bid", lead := "Bi".toList, last := 'd'},
      "Binna".toList⟩,rfl⟩,
    ⟨⟨{key := "kf", lead := "k".toList, last := 'f'},
      "kfna".toList⟩,rfl⟩⟩

-- coverage: 8.2.43 | exactCluster | Change niṣṭhā t to n after an ā-final root beginning with a cluster and containing yaṇ.
-- reading: 8.2.43 | exactCluster | Kāśikā general prescription before prohibitions, inspecting the current root alone, excluding prefixes | Visible root boundaries after earlier changes, ending and intervening segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactCluster : RuleExact "8.2.43" (test (operations .cluster)) (prescription .cluster) := by
  exact ⟨prescription_iff .cluster,
    ⟨⟨{key := "mlE", lead := "ml".toList, last := 'A'},
      "mlAna".toList⟩,rfl⟩,
    ⟨⟨{key := "snA", lead := "sn".toList, last := 'A'},
      "snAna".toList⟩,rfl⟩⟩

-- coverage: 8.2.45 | exactMarker | Change niṣṭhā t to n after roots with o as an it marker.
-- reading: 8.2.45 | exactMarker | Kāśikā includes assigned markers, including the class from sūṅ, with direct affix contact | Upstream marker inventory of the root after class assignment, visible root and affix history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactMarker : RuleExact "8.2.45" (test (operations .oMarker)) (prescription .oMarker) := by
  exact ⟨prescription_iff .oMarker,
    ⟨⟨{key := "lasj", lead := "la".toList, last := 'g', markers := ['o']},
      "lagna".toList⟩,rfl⟩,
    ⟨⟨{key := "lasj", lead := "la".toList, last := 'g'},
      "lagna".toList⟩,rfl⟩⟩

-- coverage: 8.2.46 | exactKshi | Replace niṣṭhā t by n after long ī of kṣi, excluding short i.
-- reading: 8.2.46 | exactKshi | Kāśikā contact after lengthening, with no presumption that every kṣi has lengthened | Root identity, actual final vowel after earlier choices, suffix and intervening segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactKshi : RuleExact "8.2.46" (test (operations .kshi)) (prescription .kshi) := by
  exact ⟨prescription_iff .kshi,
    ⟨⟨{key := "kzi", lead := "kz".toList, last := 'I'},
      "kzIna".toList⟩,rfl⟩,
    ⟨⟨{key := "kzi", lead := "kz".toList, last := 'i'},
      "kzina".toList⟩,rfl⟩⟩

-- coverage: 8.2.47 | exactShyai | Change niṣṭhā t to n after śyai except for a tactile quality.
-- reading: 8.2.47 | exactShyai | Kāśikā includes even subordinate touch in the exception, but disease as such does not block n | Lexical root, meanings including subordinate qualities, visible root and suffix history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactShyai : RuleExact "8.2.47" (test (operations .shyai)) (prescription .shyai) := by
  exact ⟨prescription_iff .shyai,
    ⟨⟨{key := "SyE", lead := "S".toList, last := 'I', meanings := [.disease]},
      "SIna".toList⟩,rfl⟩,
    ⟨⟨{key := "SyE", lead := "S".toList, last := 'I', meanings := [.tactile]},
      "SIna".toList⟩,rfl⟩⟩

-- coverage: 8.2.48 | exactAnc | Change niṣṭhā t to n after añc when there is no apādāna in the construction.
-- reading: 8.2.48 | exactAnc | Kāśikā verbal identity and role restriction, distinct from añj | Root key, prior kāraka analysis, visible root and suffix history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAnc : RuleExact "8.2.48" (test (operations .anc)) (prescription .anc) := by
  exact ⟨prescription_iff .anc,
    ⟨⟨{key := "aYc", lead := "a".toList, last := 'k'},
      "akna".toList⟩,rfl⟩,
    ⟨⟨{key := "aYc", lead := "a".toList, last := 'k', meanings := [.source]},
      "akna".toList⟩,rfl⟩⟩

-- coverage: 8.2.49 | exactDiv | Change niṣṭhā t to n after div outside the desire to win.
-- reading: 8.2.49 | exactDiv | Kāśikā exclusion by motive including play directed to victory, independent of prefix | Root identity, intended sense, visible root and suffix history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDiv : RuleExact "8.2.49" (test (operations .div)) (prescription .div) := by
  exact ⟨prescription_iff .div,
    ⟨⟨{key := "div", lead := "dy".toList, last := 'U', preverbs := ["pari"]},
      "dyUna".toList⟩,rfl⟩,
    ⟨⟨{key := "div", lead := "dy".toList, last := 'U', meanings := [.aimingToWin]},
      "dyUna".toList⟩,rfl⟩⟩

-- coverage: 8.2.50 | exactVa | Change niṣṭhā t to n after nis plus vā unless wind is the locus of the event.
-- reading: 8.2.50 | exactVa | Kāśikā n substitution, the wind may still serve as instrument, with later ṇatva separate | Lexical root, ordered preverbs, semantic bearer of the event, visible root and suffix history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactVa : RuleExact "8.2.50" (test (operations .va)) (prescription .va) := by
  exact ⟨prescription_iff .va,
    ⟨⟨{key := "vA", lead := "v".toList, last := 'A', preverbs := ["nis"], meanings := [.windInstrument]},
      "vAna".toList⟩,rfl⟩,
    ⟨⟨{key := "vA", lead := "v".toList, last := 'A', preverbs := ["nis"], meanings := [.windBearer]},
      "vAna".toList⟩,rfl⟩⟩

-- coverage: 8.2.51 | exactShush | Replace niṣṭhā t with k after śuṣ.
-- reading: 8.2.51 | exactShush | Kāśikā applies to both kta and ktavatu, without a prefix restriction | Lexical key, current root, affix identity and intervening segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactShush : RuleExact "8.2.51" (test (operations .shush)) (prescription .shush) := by
  exact ⟨prescription_iff .shush,
    ⟨⟨{key := "Suz", lead := "Su".toList, last := 'z', ending := .ktavatu},
      "Suzkavat".toList⟩,rfl⟩,
    ⟨⟨{key := "Suz", lead := "Su".toList, last := 'z', ending := .other},
      "Suzka".toList⟩,rfl⟩⟩

-- coverage: 8.2.52 | exactPac | Replace niṣṭhā t with v after pac.
-- reading: 8.2.52 | exactPac | Kāśikā applies to both kta and ktavatu after the current root form, normally pak | Lexical key, earlier root changes, affix identity and intervening segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactPac : RuleExact "8.2.52" (test (operations .pac)) (prescription .pac) := by
  exact ⟨prescription_iff .pac,
    ⟨⟨{key := "pac", lead := "pa".toList, last := 'k'},
      "pakva".toList⟩,rfl⟩,
    ⟨⟨{key := "pac", lead := "pa".toList, last := 'k'},
      "pakna".toList⟩,rfl⟩⟩

-- coverage: 8.2.53 | exactKshai | Replace niṣṭhā t with m after kṣai.
-- reading: 8.2.53 | exactKshai | Kāśikā mandatory m for both kta and ktavatu, with no prefix restriction | Lexical key, current root, affix identity and intervening segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactKshai : RuleExact "8.2.53" (test (operations .kshai)) (prescription .kshai) := by
  exact ⟨prescription_iff .kshai,
    ⟨⟨{key := "kzE", lead := "kz".toList, last := 'A'},
      "kzAma".toList⟩,rfl⟩,
    ⟨⟨{key := "kzE", lead := "kz".toList, last := 'A'},
      "kzAta".toList⟩,rfl⟩⟩

-- coverage: 8.2.54 | exactStyai | After pra plus styai allow m or retained t in both niṣṭhā affixes.
-- reading: 8.2.54 | exactStyai | Kāśikā choice after saṃprasāraṇa, which removes the basis for n from 43 | Lexical key, ordered preverbs, root after earlier changes, affix and insertions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactStyai : RuleExact "8.2.54" (test (operations .styai)) (prescription .styai) := by
  exact ⟨prescription_iff .styai,
    ⟨⟨{key := "styE", lead := "st".toList, last := 'I', preverbs := ["pra"], ending := .ktavatu},
      "stImavat".toList⟩,rfl⟩,
    ⟨⟨{key := "styE", lead := "st".toList, last := 'I', preverbs := ["pra"]},
      "stIna".toList⟩,rfl⟩⟩

-- coverage: 8.2.56 | exactOptional | For nud, vid of inquiry, und, trā, ghrā and hrī allow n with accompanying d change or retained t in either niṣṭhā.
-- reading: 8.2.56 | exactOptional | Kāśikā restricts vid to vicāra and includes hrī although n was not obligatory there | Dictionary identity distinguishing vid homonyms, visible root and affix history before devoicing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactOptional : RuleExact "8.2.56" (test (operations .optional)) (prescription .optional) := by
  exact ⟨prescription_iff .optional,
    ⟨⟨{key := "vid.vicAra", lead := "vi".toList, last := 'd'},
      "vinna".toList⟩,rfl⟩,
    ⟨⟨{key := "vid.lABa", lead := "vi".toList, last := 'd'},
      "vinna".toList⟩,rfl⟩⟩

-- coverage: 8.2.57 | exactProhibition | Preserve niṣṭhā t against n for dhyā, khyā, pṝ, mūrch and mad.
-- reading: 8.2.57 | exactProhibition | Kāśikā prohibition of the substitutions of 42 and 43 for both affixes | Dictionary key, visible root and suffix history before further assimilation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactProhibition : RuleExact "8.2.57" (test (operations .block)) (prescription .block) := by
  exact ⟨prescription_iff .block,
    ⟨⟨{key := "mad", lead := "ma".toList, last := 'd'},
      "madta".toList⟩,rfl⟩,
    ⟨⟨{key := "mad", lead := "ma".toList, last := 'd'},
      "manna".toList⟩,rfl⟩⟩

-- coverage: 8.2.58 | exactVitta | For vid of obtainment keep kta t in the lexical senses of possessions or a recognized person.
-- reading: 8.2.58 | exactVitta | Kāśikā retention of t against n, limited to kta with lābha vid | Root homonym, lexical sense, current root and affix history before dt becomes tt | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactVitta : RuleExact "8.2.58" (test (operations .vitta)) (prescription .vitta) := by
  exact ⟨prescription_iff .vitta,
    ⟨⟨{key := "vid.lABa", lead := "vi".toList, last := 'd', meanings := [.wealth]},
      "vidta".toList⟩,rfl⟩,
    ⟨⟨{key := "vid.lABa", lead := "vi".toList, last := 'd'},
      "vidta".toList⟩,rfl⟩⟩

-- coverage: 8.2.59 | exactBhitta | Retain kta t after bhid when naming a fragment without expressing a splitting action.
-- reading: 8.2.59 | exactBhitta | Kāśikā lexical noun śakala, excluding an expressed act even when a fragment is involved | Root identity and lexical vs action meaning, root and affix history before dt becomes tt | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactBhitta : RuleExact "8.2.59" (test (operations .bhitta)) (prescription .bhitta) := by
  exact ⟨prescription_iff .bhitta,
    ⟨⟨{key := "Bid", lead := "Bi".toList, last := 'd', meanings := [.fragment]},
      "Bidta".toList⟩,rfl⟩,
    ⟨⟨{key := "Bid", lead := "Bi".toList, last := 'd', meanings := [.fragment,.splitting]},
      "Bidta".toList⟩,rfl⟩⟩

/-- Combine the alternatives at an inspected contact with any
prior candidates. A specific result replaces the full prior list,
so retention in a prohibition cannot be mistaken for inaction. -/
def overrideWith (s : Frame) (prior : List Sounds) (r : NRule) : List Sounds :=
  match operations r s with
  | [] => prior
  | ys => ys

theorem overridden (s : Frame) (r : NRule) (prior : List Sounds)
    (applicable : ∃ w, prescription r ⟨s,w⟩) (out : Sounds) :
    out ∈ overrideWith s prior r ↔ prescription r ⟨s,out⟩ := by
  obtain ⟨w,hw⟩ := applicable
  rw [← prescription_iff,test_iff] at hw ⊢
  change w ∈ operations r s at hw
  change out ∈ overrideWith s prior r ↔ out ∈ operations r s
  unfold overrideWith
  cases h : operations r s <;> simp [h] at hw ⊢

theorem competing :
    let a : Frame := {key := "nud", lead := ['n','u'], last := 'd'}
    let b : Frame := {key := "mad", lead := ['m','a'], last := 'd'}
    operations .contact a = ["nunna".toList] ∧
    overrideWith a (operations .contact a) .optional = ["nunna".toList,"nudta".toList] ∧
    operations .contact b = ["manna".toList] ∧
    overrideWith b (operations .contact b) .block = ["madta".toList] := by decide

theorem samprasarana :
    let s : Frame := {key := "styE", lead := ['s','t'], last := 'I', preverbs := ["pra"]}
    operations .cluster s = [] ∧ operations .styai s = ["stIma".toList,"stIta".toList] := by
  decide

end Panini.Certified.FinalConsonants
