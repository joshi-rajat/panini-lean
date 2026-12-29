import Panini.Batch.B006
import Panini.Batch.B042
import Panini.Batch.B066
import Panini.Batch.B126
import Panini.Batch.B148
import Panini.Batch.B153
import Panini.Batch.B159
import Panini.Batch.B163
import Panini.Batch.B170
import Panini.Batch.B188
import Panini.Batch.B199
import Panini.Batch.B200
import Panini.Grammar.Paradigm

/-!
# Agent nouns with disappearing and surviving endings

The input specifies a lexical root, the left member and its status,
the register and the remaining words **in the same pāda**. We use
B042's local candidate set and an explicit subset of its roots. The
principal output is a pair of constituents, before joining, accent,
ṣatva, ṇatva or final consonant changes. Separate continuations below
apply to specified environments only. Rejection is local to these rules.

The Kāśikā's contrasts and the scope of each extension
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.69.htm
-/

namespace Panini.Derivation.ZeroNouns
open Panini.Batch
open B042 (Root Left Register Krt Role Janadi)

structure Input where
  root : Root
  left : Left
  register : Register := .ordinary
  following : List String := []
  deriving DecidableEq, Repr

def Input.options (q : Input) : List Krt :=
  B042.choices q.root q.left q.register q.following

/-!
These citations have supplied it analysis. The recitational i in the
four vi-family items is omitted. Nasal yu is represented as a unit
identified by the ñyuṭ entry and is expanded only after marker erasure.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
-/

def citation : Krt → Option (List B006.Segment)
  | .kvin => some [.indicator .k, .audible .v, .indicator .n]
  | .kvip => some [.indicator .k, .audible .v, .indicator .p]
  | .nvi => some [.indicator .«ṇ», .audible .v]
  | .vit => some [.audible .v, .indicator .«ṭ»]
  | .kan => some [.indicator .k, .audible .a, .indicator .«ñ»]
  | .an => some [.audible .a, .indicator .«ṇ»]
  | .nyut => some [.indicator .«ñ», .audible .y, .audible .u, .indicator .«ṭ»]
  | _ => none

def marks (xs : List B006.Segment) : List Sound :=
  xs.filterMap fun | .indicator seg => some seg | _ => none

def affix (xs : List B006.Segment) : B126.Affix :=
  ⟨.krt, marks xs, (B006.residual xs).map B126.Phone.p⟩

def grade (xs : List B006.Segment) : B170.Marker :=
  if .«ṇ» ∈ marks xs then .nit else if .«ñ» ∈ marks xs then .nyit else .plain

def suffix (k : Krt) (xs : List B006.Segment) : List Char :=
  let rest := B126.viResidue (affix xs).body
  B159.glideAffix (k == .nyut) (rest.map (fun c => B175.code c.radical))

def tail? (k : Krt) : Option String := (citation k).map (fun xs => String.mk (suffix k xs))

-- coverage: 6.1.67 | zero_iff | Exactly kvin, kvip, ṇvi and viṭ in the represented inventory disappear by singleton v loss.
-- connects: Panini.Batch.B006 | Panini.Batch.B126 | zero_iff | The silent class amounts to the singleton v residue, not apṛkta alone.
theorem zero_iff (k : Krt) :
    (tail? k = some "" ↔ k ∈ [.kvin, .kvip, .nvi, .vit]) ∧
    (tail? k = some "" ↔ (citation k).map B006.residual = some [.v]) := by
  cases k <;> decide

-- coverage: 7.1.1 | audible | The marked yu of ñyuṭ gives ana, while the two singleton a residues survive.
-- connects: Panini.Batch.B006 | Panini.Batch.B159 | audible | Removing different indicators distinguishes singleton a from the yu unit that expands.
theorem audible :
    ([Krt.kan, .an, .nyut].map tail? = [some "a", some "a", some "ana"]) ∧
    ([Krt.kan, .an, .nyut, .kvin].map (fun k =>
      (citation k).map (fun xs => B006.aprkta (.affix xs)))) =
      [some true, some true, some false, some true] := by decide

def nasalRoot : Janadi → B153.NasalRoot
  | .jan => .jan | .san => .san | .khan => .khan | .kram => .kram | .gam => .gam

/-- Only the SLP1 symbols used by these second members are converted. -/
def spell (cs : List Char) : String :=
  String.join (cs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'K' => "kh" | 'B' => "bh"
    | 'S' => "ś" | 'f' => "ṛ" | 'Y' => "ñ" | c => String.singleton c)

def tuk (xs : List B006.Segment) (x : B126.Phone) : List Char :=
  (B126.beforeKrt [] x (affix xs)).map fun
    | .ii => 'I' | .uu => 'U' | c => B175.code c.radical

/-- The selected root operations. Only the marked branches require the
special nasal or tuk window. Unsupported roots have no output. -/
def bases (r : Root) (k : Krt) (xs : List B006.Segment) : List (List Char) :=
  match r with
  | .sprs => ["spfS".toList]
  | .yuj => ["yuj".toList]
  | .drs .resemblance => ["dfS".toList]
  | .suAdadi => ['s' :: tuk xs .uu]
  | .vid _ => ["vid".toList]
  | .bhid => ["Bid".toList]
  | .ji => ['j' :: tuk xs (.p .i)]
  | .ni => ['n' :: tuk xs .ii]
  | .bhaj => ["Baj".toList]
  | .sah => ["sah".toList]
  | .vah => ["vah".toList]
  | .janadi j => if k = .vit then B153.nasal (nasalRoot j) .vit else []
  | .ad => ["ad".toList]
  | _ => []

def prior (q : Input) (k : Krt) : Option String :=
  match q.left with
  | .bare => some ""
  | .preverb s => some s
  | .nominal s _ =>
    match q.root with
    | .drs .resemblance =>
      if s = "tyad" then some (B148.finalLongA s)
      else B148.comparisonLeft s (if k = .kan then .drsa else .drk)
    | _ => some s

structure Reading where
  aff : Krt
  first : String
  second : String
  deriving DecidableEq, Repr

def realize (q : Input) (k : Krt) : List Reading :=
  match citation k, prior q k with
  | some xs, some left =>
    (bases q.root k xs).map fun b =>
      ⟨k, left, spell (B170.strengthen (.ordinary (grade xs)) b ++ suffix k xs)⟩
  | _, _ => []

def derive (q : Input) : List Reading := q.options.flatMap (realize q)

def recover (q : Input) (x y : String) : List Krt :=
  ((derive q).filter fun r => r.first == x && r.second == y).map Reading.aff

theorem recovery (q : Input) (x y : String) (k : Krt) :
    k ∈ recover q x y ↔ k ∈ q.options ∧ ⟨k,x,y⟩ ∈ realize q k := by
  simp only [recover, List.mem_map, List.mem_filter, derive, List.mem_flatMap,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨j,l,r⟩, ⟨⟨a,h,hr⟩,hx,hy⟩,hk⟩
    have ha : j = a := by
      unfold realize at hr
      split at hr
      · obtain ⟨_,_,he⟩ := List.mem_map.mp hr
        exact (congrArg Reading.aff he).symm
      · contradiction
    change l = x at hx
    change r = y at hy
    change j = k at hk
    subst j k l r
    exact ⟨h,hr⟩
  · rintro ⟨h,hr⟩
    exact ⟨⟨k,x,y⟩, ⟨⟨k,h,hr⟩,rfl,rfl⟩,rfl⟩

/-!
## Differences masked by a zero ending

For spṛś we illustrate a final voiced stop and its two continuations
at pause. The input left member in this display must need no further
sandhi. In the yuj dual we take the i-marked yuj, not its homonym.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

def stopWords (pre : String) (stop : Sound) : List String :=
  match B200.varga stop with
  | some place => (B200.finalStop place none).map fun seg =>
    pre ++ String.singleton (B175.code seg)
  | none => []

def dropsSu (seg : Sound) : Bool :=
  (B126.endingResidue (.p seg) .neither .su [.p .s]).isEmpty

def touch (s : String) (role : Role) : List String :=
  (derive ⟨.sprs, .nominal s role, .ordinary, []⟩).flatMap fun r =>
    if r.aff = .kvin ∧ r.second.toList.getLast? = some 'ś' ∧ dropsSu .«ś» then
      (B188.shAlternatives .sprshKvin true).flatMap fun seg =>
        stopWords (r.first ++ String.mk r.second.toList.dropLast) (B188.voiceFinal seg)
    else []

-- coverage: 3.2.58 | touch_iff | Pausal spṛg and spṛk after a supplied nominal first member, unless its lemma is udaka.
-- coverage: 8.2.62 | touch_iff | The ś of spṛś with kvin reaches a velar after loss of su.
-- connects: Panini.Batch.B042 | Panini.Batch.B188 | touch_iff | Only the licensed spṛś reading reaches the kvin-specific velar operation.
-- connects: Panini.Batch.B188 | Panini.Batch.B200 | touch_iff | The voiced velar allows both g and k at pause.
theorem touch_iff (s : String) (role : Role) :
    touch s role = if s = "udaka" then [] else [s ++ "spṛg", s ++ "spṛk"] := by
  by_cases h : s = "udaka"
  · subst s
    rfl
  · rw [if_neg h]
    have hq : (Input.mk .sprs (.nominal s role) .ordinary []).options = [.kvin] := by
      simp [Input.options, B042.choices, h]
    unfold touch derive
    rw [hq]
    change [(s ++ "spṛ") ++ "g", (s ++ "spṛ") ++ "k"] = _
    simp [String.append_assoc]

/-- The dual assumes bare yuj or a supplied left member such as pra
or aśva which needs no further junction edit. -/
def yujDual (l : Left) : List (Krt × String) :=
  (derive ⟨.yuj,l,.ordinary,[]⟩).flatMap fun r =>
    if r.second = "yuj" then
      (B163.nonNeuter [.listed .y, .listed .u, .listed .j]
        (.yuj (some .i) (l != .bare)) .au).map fun stem =>
          let body := match stem.body.map B163.Phone.base with
            | [.y,.u,.n,.j] =>
              let pair := B199.contact .internal .dental (.stop .nasal) .palatal (.stop .third)
              [Sound.y, .u, pair.1, pair.2]
            | ps => ps
          (r.aff, r.first ++ spell (body.map B175.code) ++ B063.sup .nom .du)
    else []

-- coverage: 3.2.59 | dual_contrast | Independent yuj selects kvin, opposed to yuj with a nominal or prefix.
-- coverage: 7.1.71 | dual_contrast | Num and subsequent palatal assimilation in the independent strong dual alone.
-- connects: Panini.Batch.B042 | Panini.Batch.B163 | dual_contrast | The same companion analysis switches the zero suffix and suppresses num.
-- connects: Panini.Batch.B163 | Panini.Batch.B199 | dual_contrast | Inserted dental n before j becomes palatal ñ in the dual.
theorem dual_contrast (s : String) (role : Role) :
    yujDual .bare = [(.kvin, "yuñjau")] ∧
    yujDual (.nominal s role) = [(.kvip, s ++ "yujau")] ∧
    yujDual (.preverb s) = [(.kvip, s ++ "yujau")] := by
  have join : (s ++ "yuj") ++ "au" = s ++ "yujau" := String.append_assoc _ _ _
  rw [← join]
  exact ⟨rfl,rfl,rfl⟩

-- coverage: 3.2.60 | comparison | Kañ and kvin in the three sampled pronoun comparisons, neither reading for literal sight.
-- coverage: 6.3.91 | comparison | Both comparison endings share the ā substituted for the pronoun final.
-- connects: Panini.Batch.B042 | Panini.Batch.B148 | comparison | Project the selected pronoun into the long-ā formation on both branches.
theorem comparison (s : String) (h : s ∈ ["tyad","tad","yad"]) (role : Role)
    (m : B042.DrsSense) (v : Register) (rest : List String) :
    derive ⟨.drs m, .nominal s role,v,rest⟩ =
      if m = .resemblance then
        [⟨.kan,B148.finalLongA s,"dṛśa"⟩, ⟨.kvin,B148.finalLongA s,"dṛś"⟩]
      else [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> cases m <;> rfl

-- coverage: 3.2.61 | kvip_contrast | With a supplied nominal the short vowel of ji receives tuk, whereas nī and adādi sū do not. Tudādi sū is excluded.
-- coverage: 6.1.71 | kvip_contrast | The p marker survives for tuk even though the class suffix itself disappears.
-- connects: Panini.Batch.B042 | Panini.Batch.B126 | kvip_contrast | Apply the quantity test after licensed kvip, with the other sū as a lexical control.
theorem kvip_contrast (s : String) (role : Role) (v : Register) (rest : List String) :
    let f := fun r => derive ⟨r,.nominal s role,v,rest⟩
    f .ji = [⟨.kvip,s,"jit"⟩] ∧ f .ni = [⟨.kvip,s,"nī"⟩] ∧
    f .suAdadi = [⟨.kvip,s,"sū"⟩] ∧ f .suTudadi = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def vidSenses (s : String) (role : Role) (w : String) : List B042.VidSense :=
  [B042.VidSense.know,.exist,.consider,.acquire].filter fun m =>
    (recover ⟨.vid m,.nominal s role,.ordinary,[]⟩ s w).contains .kvip

/-- A form-level result in a common frame. Further semantic constraints
on the left noun are outside this test of licensed vid homonyms. -/
theorem vid_ambiguity (s : String) (role : Role) (w : String) :
    vidSenses s role w = if w = "vid" then [.know,.exist,.consider] else [] := by
  have eq (m : B042.VidSense) :
      derive ⟨.vid m,.nominal s role,.ordinary,[]⟩ =
        if m = .acquire then [] else [⟨.kvip,s,"vid"⟩] := by
    cases m <;> rfl
  by_cases h : w = "vid"
  · subst w
    simp [vidSenses, recover, eq]
  · simp [vidSenses, recover, eq, h, Ne.symm h]

/-!
## Vedic extensions

The vāh branch is carried into the short-a upapada feminine rule.
Here and below the ñyuṭ output is the second member vāhana before
any cross-member ṇatva. No metrical context is inferred for a new
sentence from the result of this morphological continuation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.67.htm
-/

def member : Left → String
  | .bare => "" | .nominal s _ | .preverb s => s

-- coverage: 3.2.62 | first_extension | Bhaj gives bhāj with either a nominal or a preverb in each register.
-- coverage: 3.2.63 | first_extension | Sah gives sāh under the companion condition only in the Vedic registers.
-- coverage: 7.2.116 | first_extension | The silent ṇvi leaves a strengthened penultimate in bhāj and sāh.
-- connects: Panini.Batch.B042 | Panini.Batch.B170 | first_extension | Resolve companion and register gates before selecting the ordinary ṇit grade.
theorem first_extension (l : Left) (v : Register) (rest : List String) :
    derive ⟨.bhaj,l,v,rest⟩ =
      (if l = .bare then [] else [⟨.nvi,member l,"bhāj"⟩]) ∧
    derive ⟨.sah,l,v,rest⟩ =
      (if l = .bare ∨ v = .ordinary then [] else [⟨.nvi,member l,"sāh"⟩]) := by
  cases l <;> cases v <;> exact ⟨rfl,rfl⟩

def lexical : List String := ["kavya","purīṣa","purīṣya"]

-- coverage: 3.2.64 | vah_split | With an eligible nominal the default Vedic ṇvi branch gives vāh before further stem or boundary work.
-- coverage: 3.2.65 | vah_split | The three fixed nouns require the expanded ending regardless of the rest of this pāda.
-- coverage: 3.2.66 | vah_split | Havya reaches vāhana at pāda end and vāh otherwise, in the two Vedic registers.
-- connects: Panini.Batch.B042 | Panini.Batch.B159 | vah_split | The metrical and lexical choice gates expansion of yu to ana.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | vah_split | Both endings grade vah to vāh, only ñyuṭ contributes an extra ana.
theorem vah_split (s : String) (role : Role) (v : Register) (rest : List String) :
    derive ⟨.vah,.nominal s role,v,rest⟩ =
      if v = .ordinary then [] else
      if s ∈ lexical ∨ (s = "havya" ∧ rest = []) then [⟨.nyut,s,"vāhana"⟩]
      else [⟨.nvi,s,"vāh"⟩] := by
  unfold derive Input.options B042.choices
  change (if v = .ordinary then [] else [B042.vahChoice s rest]).flatMap _ = _
  by_cases hv : v = .ordinary
  · simp [hv]
  rw [if_neg hv, if_neg hv]
  unfold B042.vahChoice lexical
  split
  · rename_i h
    rw [if_pos (Or.inl h)]
    rfl
  · rename_i h
    split
    · rename_i he
      rw [if_pos (Or.inr he)]
      rfl
    · rename_i he
      rw [if_neg (not_or.mpr ⟨h,he⟩)]
      rfl

def feminine (s : String) (role : Role) (v : Register) (rest : List String) :
    List (B066.Affix × String) :=
  (derive ⟨.vah,.nominal s role,v,rest⟩).filterMap fun r =>
    B066.lexical .chandas (.compound .upapada r.first r.second)

-- coverage: 4.1.61 | feminine_iff | Exactly short-a companions of the Vedic vāh output reach the upapada ṅīṣ continuation.
-- connects: Panini.Batch.B042 | Panini.Batch.B066 | feminine_iff | Changing the pāda position or the first lemma can remove the input required for auhī.
theorem feminine_iff (s : String) (role : Role) (v : Register) (rest : List String) :
    feminine s role v rest = [(.ngis,String.mk s.toList.dropLast ++ "auhī")] ↔
      v ≠ .ordinary ∧ s ∉ lexical ∧ (s = "havya" → rest ≠ []) ∧
        s.toList.getLast? = some 'a' := by
  unfold feminine
  rw [vah_split]
  by_cases h : v = .ordinary
  · simp [h]
  rw [if_neg h]
  split
  · rename_i hx
    rcases hx with hx | ⟨hx,hr⟩
    · simp [B066.lexical,hx]
    · simp [B066.lexical,hx,hr]
  · rename_i hx
    have h₁ := (not_or.mp hx).1
    have h₂ : s = "havya" → rest ≠ [] := fun he hr => hx (.inr ⟨he,hr⟩)
    rw [and_iff_right h, and_iff_right h₁, and_iff_right h₂]
    by_cases f : s.data.getLast? = some 'a' <;> simp [B066.lexical,List.filterMap_cons,f]

theorem recover_position (role : Role) (v : Register) (rest : List String) :
    let q : Input := ⟨.vah,.nominal "havya" role,v,rest⟩
    (recover q "havya" "vāhana" = [.nyut] ↔ v ≠ .ordinary ∧ rest = []) ∧
    (recover q "havya" "vāh" = [.nvi] ↔ v ≠ .ordinary ∧ rest ≠ []) := by
  cases v <;> cases rest <;> simp [recover, vah_split, lexical]

def longStem : Janadi → String
  | .jan => "jā" | .san => "sā" | .khan => "khā" | .kram => "krā" | .gam => "gā"

-- coverage: 3.2.67 | janadi | Five roots yield a long-ā second member only with a companion in a Vedic register.
-- coverage: 6.4.41 | janadi | Viṭ licenses the contraction of an and am before its own audible residue disappears.
-- connects: Panini.Batch.B042 | Panini.Batch.B153 | janadi | Select viṭ by context and preserve its identity through the nasal-root substitution.
theorem janadi (j : Janadi) (l : Left) (v : Register) (rest : List String) :
    derive ⟨.janadi j,l,v,rest⟩ =
      if l = .bare ∨ v = .ordinary then [] else [⟨.vit,member l,longStem j⟩] := by
  cases j <;> cases l <;> cases v <;> rfl

/-!
## Ad and its object

We retain the general object aṇ alongside viṭ as in B042, following
the Kāśikā's explanation of the separate restriction at kravya.
The received form in the cooked-meat interpretation uses an independently
supplied pakvamāṃsa analysis. For that one received spelling the first
member is replaced **after** aṇ is licensed. This is a single lexical
stipulation following the Siddhāntakaumudī, not a productive synonym
substitution or a claim to list all words for eating cooked meat.
* https://sanskritvidya.com/panini/3/2/69
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

-- coverage: 3.2.68 | ad_choices | For ad the object anna retains aṇ alone. Other nominal objects license viṭ in all three registers.
-- coverage: 3.2.69 | ad_choices | Literal kravya removes the general aṇ reading while retaining viṭ. Non-object roles are outside this comparison.
-- connects: Panini.Batch.B042 | Panini.Batch.B170 | ad_choices | The blocking contrast determines whether ad survives or gives the strengthened a-stem āda.
theorem ad_choices (s : String) (role : Role) (v : Register) (rest : List String) :
    derive ⟨.ad,.nominal s role,v,rest⟩ =
      if role = .object then
        (if s = "anna" then [] else [⟨.vit,s,"ad"⟩]) ++
        (if s = "kravya" then [] else [⟨.an,s,"āda"⟩])
      else [] := by
  cases role with
  | agent | instrument => rfl
  | object =>
    by_cases h : s = "anna"
    · subst s
      rfl
    by_cases k : s = "kravya"
    · subst s
      rfl
    have opt : (Input.mk .ad (.nominal s .object) v rest).options = [.vit,.an] := by
      simp [Input.options,B042.choices,h,k]
    unfold derive
    rw [opt,if_pos rfl,if_neg h,if_neg k]
    rfl

inductive Food where
  | anna | sasya | raw | prepared
  deriving DecidableEq, Repr

def Food.lemma : Food → String
  | .anna => "anna" | .sasya => "sasya" | .raw => "kravya"
  | .prepared => "pakvamāṃsa"

def received (food : Food) (r : Reading) : Option Reading :=
  if food = .prepared then
    if r.aff = .an ∧ r.first = "pakvamāṃsa" then some {r with first := "kravya"}
    else none
  else some r

def adStem (r : Reading) : Option String := do
  match r.first.toList.reverse, r.second.toList with
  | 'a' :: cs, x :: xs =>
    let qty ← match x with
      | 'a' => some B128.Qty.short
      | 'ā' => some B128.Qty.long
      | _ => none
    let joint := B128.homogeneous [] .a .short .a qty []
    return String.mk cs.reverse ++ spell joint ++ String.mk xs
  | _, _ => none

def foodStems (food : Food) : List (Krt × String) :=
  let q : Input := ⟨.ad,.nominal food.lemma .object,.ordinary,[]⟩
  ((derive q).filterMap (received food)).filterMap fun r =>
    (adStem r).map (r.aff, ·)

-- coverage: 6.1.101 | food_stems | A short final a joins the short a of ad and the strengthened initial ā of āda to the same long vowel.
-- connects: Panini.Batch.B128 | Panini.Batch.B170 | food_stems | Merger hides the quantity contrast at the start of the second member, leaving the final vowel diagnostic.
theorem food_stems (food : Food) :
    foodStems food = match food with
      | .anna => [(.an,"annāda")]
      | .sasya => [(.vit,"sasyād"), (.an,"sasyāda")]
      | .raw => [(.vit,"kravyād")]
      | .prepared => [(.an,"kravyāda")] := by
  cases food <;> decide

def nominatives (stem : String) : List String :=
  match stem.toList.reverse with
  | 'd' :: cs => if dropsSu .d then stopWords (String.mk cs.reverse) .d else []
  | 'a' :: _ => (Grammar.Paradigm.derive? stem .masc .nom 1).getD []
  | _ => []

def foodWords (food : Food) : List String :=
  (foodStems food).flatMap fun p => nominatives p.2

-- coverage: 6.1.68 | food_words | Singleton s of su disappears after consonant-final ad, unlike the a-stem output.
-- coverage: 8.4.56 | food_words | A final dental stop at pause gives voiced and unvoiced spellings, preserving the same object analysis.
-- connects: Panini.Batch.B126 | Panini.Batch.B200 | food_words | Loss of su exposes dental d to optional unvoicing.
-- connects: Panini.Batch.B042 | Panini.Grammar.Paradigm | food_words | The competing aṇ derivative follows the regular masculine a-stem declension.
theorem food_words (food : Food) :
    foodWords food = match food with
      | .anna => ["annādaḥ"]
      | .sasya => ["sasyād","sasyāt","sasyādaḥ"]
      | .raw => ["kravyād","kravyāt"]
      | .prepared => ["kravyādaḥ"] := by
  unfold foodWords
  rw [food_stems]
  cases food <;> decide

def interpret (word : String) : List Food :=
  [Food.anna,.sasya,.raw,.prepared].filter fun f => (foodWords f).contains word

theorem interpret_iff (word : String) (f : Food) :
    f ∈ interpret word ↔ word ∈ foodWords f := by
  cases f <;> simp [interpret]

/-- Optional voicing changes the number of strings per reading, yet
no two object analyses can license the same nominative in this sample. -/
theorem unique_food (word : String) (f g : Food)
    (hf : f ∈ interpret word) (hg : g ∈ interpret word) : f = g := by
  rw [interpret_iff,food_words] at hf hg
  cases f <;> cases g <;> first
    | rfl
    | (simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
       rcases hf with (rfl | rfl | rfl) <;> simp at hg)

theorem meat_readings :
    interpret "kravyād" = [.raw] ∧ interpret "kravyāt" = [.raw] ∧
    interpret "kravyādaḥ" = [.prepared] ∧ interpret "kravyāda" = [] := by
  simp only [interpret, List.filter_cons, food_words]
  decide

example : derive ⟨.sprs,.nominal "udaka" .instrument,.ordinary,[]⟩ = [] ∧
    touch "jala" .instrument = ["jalaspṛg","jalaspṛk"] ∧
    derive ⟨.drs .seeing,.nominal "tad" .object,.vedic,[]⟩ = [] ∧
    derive ⟨.vah,.preverb "pra",.vedic,[]⟩ = [] ∧
    derive ⟨.ad,.nominal "kravya" .instrument,.vedic,[]⟩ = [] := by decide

example : feminine "praṣṭha" .object .vedic [] = [(.ngis,"praṣṭhauhī")] ∧
    feminine "kavya" .object .vedic ["agniḥ"] = [] ∧
    feminine "havya" .object .mantra [] = [] ∧
    recover ⟨.vah,.nominal "havya" .object,.vedic,["agniḥ"]⟩ "havya" "vāh" = [.nvi] := by
  decide

end Panini.Derivation.ZeroNouns
