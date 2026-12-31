import Panini.Certified.Comparisons
import Panini.Certified.Diminutives
import Panini.Whole.Pass

/-!
# Compassionate names, disparaging designations and size (5.3.70–90)

Compute the winning marked suffix and its **support**. Internal akac is
already placed, including the underlying dental of 72. On all other
paths the suffix is still separate. In particular ka and kan remain
distinct and 83–84 prepare the name before suffix allomorphy.

Scope: one analysed use on the affix branch of 4.1.82. The input is a
simple word (empty rest) or two outer lexical members before sandhi,
with a simple last member. Use lowercase precomposed IAST without ai/au,
with no change in vowel count at the junction for the bahvac test.
The tape normalizes vowel tokens to the vowel codes of Comparisons,
leaving consonant spelling intact. The host and any class-term origin
are supplied, as is the usage-appropriate locus for akac. Assume ordinary
lexical senses (hut, tree, trunk, vessel, spear, sack for 88–90).
Exclude named shortness on these six special lexemes. Ranks compare
like units. We follow the specific kan and whole member loss of 82
for direct compassion on a name in ajina. Elsewhere class-term kan is
optional alongside the independently licensed choices. No extra
vārttika variants, sandhi, feminine formation, accent or inflection.

Sources: Kāśikā and Nyāsa as documented in Comparisons and Diminutives,
especially the options, deletion of the final constituent, section-
specific clipping and the unsandhied first member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.87.htm
-/

namespace Panini.Whole.ShortName

open Panini.Certified Panini.Batch
open B112 (Host Use Tape isVowel)

inductive Intent where
  | speech (u : Use)
  | measure (axis : Diminutives.Scale) (value standard : Nat)
      (motivation : Option Diminutives.Scale)

structure Input where
  first : String
  rest : String := ""
  host : Host := .nominal
  intent : Intent := .speech (.compassion .recipient)
  origin : Comparisons.Origin := .other

def tape (s : String) : Tape :=
  s.toList.map fun c => match c with
    | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ṛ' => 'f'
    | 'ṝ' => 'F' | 'ḷ' => 'x' | 'ḹ' => 'X' | _ => c

def Input.sounds (x : Input) := tape x.first ++ tape x.rest

def Input.speech (x : Input) : Comparisons.Speech :=
  ⟨x.host, match x.intent with | .speech u => some u | _ => none, x.sounds⟩

def Input.size (x : Input) : Diminutives.Comparison :=
  let w := x.first ++ x.rest
  match x.intent with
  | .speech _ => ⟨w,x.host,.other,0,0,none⟩
  | .measure axis v s n => ⟨w,x.host,axis,v,s,n⟩

def Input.branch (x : Input) : Comparisons.Branch :=
  match x.intent with
  | .speech (.knowledge ..) => .unknown
  | .speech (.disparage _) => .contempt
  | .speech (.compassion .recipient) => .compassion
  | .speech (.compassion (.instrument _)) => .policy
  | .measure .amount .. => .small
  | .measure .. => .short

theorem inside (x : Input) : Comparisons.beforeIva x.branch := by
  unfold Input.branch
  split <;> unfold Comparisons.beforeIva <;> decide

inductive Cut where
  | thac | ghan | ilac | adac | vuc
  deriving DecidableEq

inductive Ending where
  | ka | akac | kan | clip (c : Cut) | ra | dupac | starac
  deriving DecidableEq

def Cut.label : Cut → Comparisons.NameEnding
  | .thac => .existing .thac | .ghan => .existing .ghan
  | .ilac => .existing .ilac | .adac => .adac | .vuc => .vuc

def Cut.mark : Cut → B113.Affix
  | .thac => .«ṭhac» | .ghan => .ghan | .ilac => .ilac
  | .adac => .«aḍac» | .vuc => .vuc

/-! Independent entry conditions. The special lexical readings on
shortness and the naming exception are kept apart at the input. -/

def Vocal (w : Tape) := ∃ c ∈ w, isVowel c = true

def Attitude (x : Input) : Prop :=
  x.speech.sense = some (.knowledge true false) ∨
  x.speech.sense = some (.disparage false) ∨
  x.speech.sense = some (.disparage true) ∨
  Comparisons.compassionate x.speech.sense

open Diminutives (Below)

def Short (x : Input) := x.size.host ≠ .finite ∧ Below .length x.size

def Domain (x : Input) : Prop :=
  Vocal x.sounds ∧ (Attitude x ∨ Below .amount x.size ∨ Short x) ∧
    ¬ (Short x ∧ x.size.nameFrom = some .length ∧
      x.size.word ∈ ["kuṭī","śamī","śuṇḍā","kutū","kāsū","goṇī"])

open Comparisons in
def spoken (x : Input) : Bool :=
  let q : Query Speech B112.Affix := ⟨x.speech,B112.ordinary x.speech.host⟩
  test (semantic .knowledge) q || test (semantic .blame) q ||
  test (semantic .name) ⟨x.speech,.kan⟩ || test (semantic .direct) q ||
  test (semantic .means) q

open Comparisons in
theorem spoken_iff (x : Input) : spoken x ↔ Attitude x := by
  have reg := (regular_iff x.speech.host _).mp rfl
  simp only [spoken,Bool.or_eq_true,exactUnknown.iff_spec,exactBlame.iff_spec,
    exactBlameName.iff_spec,exactDirectCare.iff_spec,exactAssociatedCare.iff_spec,
    meaning,reg,and_true,Attitude,compassionate]
  by_cases h : plain x.speech.host <;> simp [h,or_assoc]

open Diminutives in
def eligible (x : Input) : Bool :=
  let q : Query Comparison B112.Affix := ⟨x.size,B112.ordinary x.size.host⟩
  x.sounds.any isVowel &&
    (spoken x || run (defaultSuffix .amount) q || run shortDefault q) &&
    !(run named ⟨x.size,.kan⟩ &&
      ["kuṭī","śamī","śuṇḍā","kutū","kāsū","goṇī"].contains x.size.word)

open Diminutives in
theorem eligible_iff (x : Input) : eligible x ↔ Domain x := by
  have reg : Ordinary x.size (B112.ordinary x.size.host) := by
    cases h : x.size.host <;> simp [Ordinary,h,B112.ordinary]
  simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    spoken_iff,exactAmount.iff_spec,exactLength.iff_spec,exactShortName.iff_spec,
    sizeSpec,lengthSpec,namedSpec,reg,Domain,Short,Vocal,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,and_true,and_assoc,or_assoc]

/-! A specific directive displaces the baseline and the optional menu.
Suppression is tested against the full set, independently of which
candidate is being queried. -/

def Loss (x : Input) :=
  x.host = .personName ∧ x.speech.sense = some (.compassion .recipient) ∧ x.rest = "ajina"

open Comparisons in
def loss (x : Input) :=
  test loseAjina ⟨⟨x.host,x.speech.sense,[[x.rest],[x.first]]⟩, ([[x.first]],.kan)⟩

open Comparisons in
theorem loss_iff (x : Input) : loss x ↔ Loss x := by
  simp only [loss,exactAjina.iff_spec,ajinaReading,Loss]
  have tail : (∃ l : List String, [x.rest] = l ++ ["ajina"]) ↔ x.rest = "ajina" := by
    constructor
    · rintro ⟨l,hl⟩
      simpa using congrArg List.getLast? hl
    · exact fun h => ⟨[],by simp [h]⟩
  simp [tail]

def Specific (x : Input) (e : Ending) : Prop :=
  (((x.speech.sense = some (.disparage true) ∧ Comparisons.plain x.speech.host) ∨
    Loss x ∨ (Short x ∧ x.size.nameFrom = some .length)) ∧ e = .kan) ∨
  (Short x ∧ (x.size.word = "kuṭī" ∨ x.size.word = "śamī" ∨ x.size.word = "śuṇḍā") ∧
    e = .ra) ∨
  (Short x ∧ x.size.word = "kutū" ∧ e = .dupac) ∨
  (Short x ∧ (x.size.word = "kāsū" ∨ x.size.word = "goṇī") ∧ e = .starac)

open Comparisons Diminutives in
def special (x : Input) : List Ending :=
  gate (test (semantic .name) ⟨x.speech,.kan⟩ || loss x || run named ⟨x.size,.kan⟩) [.kan] ++
  gate (run hut ⟨x.size,.ra⟩) [.ra] ++ gate (run vessel ⟨x.size,.«ḍupac»⟩) [.dupac] ++
  gate (run weaponBag ⟨x.size,.«ṣṭarac»⟩) [.starac]

open Comparisons Diminutives in
theorem special_iff (x : Input) (e : Ending) : e ∈ special x ↔ Specific x e := by
  simp only [special,List.mem_append,mem_gate,List.mem_singleton,Bool.or_eq_true,
    exactBlameName.iff_spec,meaning,loss_iff,exactShortName.iff_spec,namedSpec,
    exactRa.iff_spec,hutSpec,exactVessel.iff_spec,vesselSpec,
    exactWeaponBag.iff_spec,weaponSpec,Specific,Short,and_true,and_assoc,or_assoc]

def Basic (x : Input) (e : Ending) :=
  (Comparisons.plain x.host ∧ e = .ka) ∨ (¬ Comparisons.plain x.host ∧ e = .akac)

open Comparisons in
def basic (x : Input) : Ending :=
  if test offerKa ⟨(x.branch,x.host),.ka⟩ then .ka else .akac

open Comparisons in
theorem basic_iff (x : Input) (e : Ending) : e = basic x ↔ Basic x e := by
  unfold basic
  split <;> rename_i h <;>
    simp only [exactKaDomain.iff_spec,kaReading,inside x,true_and,and_true] at h <;>
    simp [Basic,h]

def Alternative (x : Input) (c : Cut) :=
  Comparisons.compassionate x.speech.sense ∧ Comparisons.longName x.speech ∧
    ((c = .adac ∨ c = .vuc) → x.first = "upa")

open Comparisons in
def extra (x : Input) (c : Cut) :=
  let q : Query NameUse NameEnding := ⟨⟨x.speech,some x.first⟩,c.label⟩
  match c with
  | .thac => test (nameMenu .thac) q
  | .ghan | .ilac => test (nameMenu .more) q
  | .adac | .vuc => test (nameMenu .upa) q

open Comparisons in
theorem extra_iff (x : Input) (c : Cut) : extra x c ↔ Alternative x c := by
  cases c <;> simp [extra,exactThac.iff_spec,exactGhanIlac.iff_spec,exactUpaName.iff_spec,
    Cut.label,nameReading,firstOptions,laterOptions,Alternative]

def Regular (x : Input) (e : Ending) :=
  Basic x e ∨ (∃ c, Alternative x c ∧ e = .clip c) ∨
    (x.origin = .classTerm ∧ x.speech.host = .personName ∧
     Comparisons.compassionate x.speech.sense ∧ e = .kan)

def cuts : List Cut := [.thac,.ghan,.ilac,.adac,.vuc]

open Comparisons in
def menu (x : Input) :=
  basic x :: (((cuts.filter (extra x)).map Ending.clip) ++
    gate (test namedClass ⟨(x.speech,x.origin),some .kan⟩) [.kan])

open Comparisons in
theorem menu_iff (x : Input) (e : Ending) : e ∈ menu x ↔ Regular x e := by
  have allCuts (c : Cut) : c ∈ cuts := by cases c <;> decide
  simp only [menu,List.mem_cons,basic_iff,List.mem_append,List.mem_map,List.mem_filter,
    allCuts,true_and,extra_iff,mem_gate,exactClassTerm.iff_spec,classReading,
    List.mem_singleton,Regular,true_or,and_true,and_assoc]
  simp [eq_comm]

def Selected (x : Input) (e : Ending) :=
  Domain x ∧ (Specific x e ∨ (¬ ∃ a, Specific x a) ∧ Regular x e)

def choose (x : Input) :=
  if eligible x then
    if (special x).isEmpty then menu x else special x
  else []

theorem choice_iff (x : Input) (e : Ending) : e ∈ choose x ↔ Selected x e := by
  simp only [choose,Selected,← eligible_iff,← special_iff,← menu_iff]
  cases eligible x <;> cases special x <;> simp

theorem choice_progress (x : Input) : Domain x ↔ ∃ e, Selected x e := by
  constructor
  · intro h
    by_cases p : ∃ a, Specific x a
    · obtain ⟨a,ha⟩ := p
      exact ⟨a,h,.inl ha⟩
    · exact ⟨basic x,h,.inr ⟨p,.inl ((basic_iff _ _).mp rfl)⟩⟩
  · rintro ⟨_,h,_⟩
    exact h

/-! Affix selection feeds the operation on the same token sequence.
Enumerating the third-vowel exception precedes the ordinary truncation. -/

def Third (x : Input) (s : String) :=
  x.host = .personName ∧ Diminutives.Clipped x.first s

def Second (w y : Tape) :=
  ∃ l v r, w = l ++ v :: r ∧ isVowel v = true ∧
    (l.filter isVowel).length = 1 ∧ y = l ++ [v]

def Trim (x : Input) (y : Tape) :=
  (∃ s, Third x s ∧ y = tape s) ∨ ((¬ ∃ s, Third x s) ∧ Second x.sounds y)

def third (x : Input) (c : Cut) :=
  Diminutives.clip ⟨x.first,x.rest,x.host == .personName,some c.mark⟩

open Diminutives in
theorem third_iff (x : Input) (c : Cut) (s : String) :
    s ∈ third x c ↔ Third x s := by
  have hc : Clippable (some c.mark) := by cases c <;> unfold Clippable <;> decide
  exact ((run_iff clip ⟨⟨x.first,x.rest,x.host == .personName,some c.mark⟩,s⟩).symm.trans
    (exactThird.iff_spec _)).trans (by simp [clipSpec,Third,hc])

def second (x : Input) (c : Cut) :=
  Comparisons.truncate (x.sounds,some c.label)

open Comparisons in
theorem second_iff (x : Input) (c : Cut) (y : Tape) :
    y ∈ second x c ↔ Second x.sounds y := by
  have hc : sectionEnding (some c.label) := by cases c <;> unfold sectionEnding <;> decide
  exact ((test_iff truncate ⟨(x.sounds,some c.label),y⟩).symm.trans
    (exactSecondVowel.iff_spec _)).trans (by simp [retained,Second,hc])

def trim (x : Input) (c : Cut) :=
  if (third x c).isEmpty then second x c else (third x c).map tape

theorem trim_iff (x : Input) (c : Cut) (y : Tape) :
    y ∈ trim x c ↔ Trim x y := by
  simp only [trim,Trim,← third_iff x c,← second_iff x c]
  cases third x c <;> simp [eq_comm,or_and_right,exists_or]

def FinalK (x : Input) :=
  x.host = .indeclinable ∧ x.sounds.getLast? = some 'k'

def Internal (x : Input) (y : Tape) :=
  (x.host = .indeclinable ∧
    ∃ z, x.sounds = z ++ ['k'] ∧ Comparisons.beforeTi (z ++ ['d']) y) ∨
  (¬ FinalK x ∧ Comparisons.beforeTi x.sounds y)

open Comparisons in
def internal (x : Input) :=
  let q : Insertion := ⟨x.branch,x.host,x.sounds⟩
  if x.host = .indeclinable ∧ x.sounds.getLast? = some 'k' then changeK q else insert q

open Comparisons in
theorem internal_iff (x : Input) (y : Tape) (h : ¬ plain x.host) :
    y ∈ internal x ↔ Internal x y := by
  let q : Insertion := ⟨x.branch,x.host,x.sounds⟩
  have hi := (test_iff insert ⟨q,y⟩).symm.trans (exactAkac.iff_spec _)
  have hd := (test_iff changeK ⟨q,y⟩).symm.trans (exactFinalK.iff_spec _)
  have hosts : x.host = .indeclinable ∨ x.host = .pronoun ∨ x.host = .finite := by
    cases e : x.host <;> simp [plain,e] at h ⊢
  simp only [inserted,dental,q,inside x,hosts,true_and] at hi hd
  simp only [Internal,FinalK,internal,← hd,← hi]
  split
  · rename_i k
    simp [k]
  · rename_i k
    have no : y ∉ changeK ⟨x.branch,x.host,x.sounds⟩ := by
      rw [hd]
      rintro ⟨hc,z,hz,_⟩
      exact k ⟨hc,List.getLast?_eq_some_iff.mpr ⟨z,hz⟩⟩
    simp [k,no]

def Support (x : Input) (e : Ending) (y : Tape) : Prop :=
  match e with
  | .clip _ => Trim x y
  | .akac => Internal x y
  | .kan => (Loss x ∧ y = tape x.first) ∨ (¬ Loss x ∧ y = x.sounds)
  | _ => y = x.sounds

def prepare (x : Input) (e : Ending) : List Tape :=
  match e with
  | .clip c => trim x c
  | .akac => internal x
  | .kan => if loss x then [tape x.first] else [x.sounds]
  | _ => [x.sounds]

theorem akac_host (x : Input) (h : Selected x .akac) : ¬ Comparisons.plain x.host := by
  simpa [Specific,Regular,Basic] using
    (show (Specific x .akac ∨ Regular x .akac) from h.2.imp_right And.right)

theorem cut_long (x : Input) (c : Cut) (h : Selected x (.clip c)) :
    2 < (x.sounds.filter isVowel).length := by
  have h' : Specific x (.clip c) ∨ Regular x (.clip c) := h.2.imp_right And.right
  simp [Specific,Regular,Basic] at h'
  exact (Comparisons.length_iff _).mpr h'.2.1.2

theorem prepared_iff (x : Input) (e : Ending) (y : Tape) (h : Selected x e) :
    y ∈ prepare x e ↔ Support x e y := by
  cases e with
  | clip c => exact trim_iff x c y
  | akac => exact internal_iff x y (akac_host _ h)
  | kan =>
    simp only [prepare,Support,← loss_iff]
    cases loss x <;> simp
  | _ => simp [prepare,Support]

private theorem locate (w : Tape) (n : Nat) (h : n < (w.filter isVowel).length) :
    ∃ l v r, w = l ++ v :: r ∧ isVowel v = true ∧ (l.filter isVowel).length = n := by
  induction w generalizing n with
  | nil => simp at h
  | cons c cs ih =>
    cases hc : isVowel c with
    | false =>
      simp [List.filter_cons,hc] at h
      obtain ⟨l,v,r,hl,hv,hn⟩ := ih n h
      exact ⟨c::l,v,r,by simp [hl],hv,by simp [List.filter_cons,hc,hn]⟩
    | true =>
      cases n with
      | zero => exact ⟨[],c,cs,rfl,hc,rfl⟩
      | succ n =>
        simp [List.filter_cons,hc] at h
        obtain ⟨l,v,r,hl,hv,hn⟩ := ih n h
        exact ⟨c::l,v,r,by simp [hl],hv,by simp [List.filter_cons,hc,hn]⟩

private theorem hasTi (w : Tape) (h : Vocal w) : ∃ y, Comparisons.beforeTi w y := by
  rcases Comparisons.splitTape w with no | ⟨l,v,r,hw,hv,hr⟩
  · obtain ⟨c,hc,hv⟩ := h
    simp [no c hc] at hv
  · exact ⟨_,l,v,r,hw,hv,hr,rfl⟩

private theorem insertion_progress (x : Input) (h : Vocal x.sounds) :
    ∃ y, Internal x y := by
  by_cases k : FinalK x
  · obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp k.2
    have v : Vocal (z ++ ['d']) := by
      obtain ⟨c,hc,hv⟩ := h
      rw [hz] at hc
      rcases List.mem_append.mp hc with p | p
      · exact ⟨c,List.mem_append.mpr (.inl p),hv⟩
      · have eq := List.mem_singleton.mp p
        subst c
        contradiction
    obtain ⟨y,hy⟩ := hasTi _ v
    exact ⟨y,.inl ⟨k.1,z,hz,hy⟩⟩
  · obtain ⟨y,hy⟩ := hasTi _ h
    exact ⟨y,.inr ⟨k,hy⟩⟩

theorem every_choice_continues (x : Input) (e : Ending) (h : Selected x e) :
    ∃ y, Support x e y := by
  cases e with
  | akac => exact insertion_progress x h.1.1
  | kan =>
    by_cases k : Loss x
    · exact ⟨_,.inl ⟨k,rfl⟩⟩
    · exact ⟨_,.inr ⟨k,rfl⟩⟩
  | clip c =>
    by_cases a : ∃ s, Third x s
    · obtain ⟨s,hs⟩ := a
      exact ⟨_,.inl ⟨s,hs,rfl⟩⟩
    · obtain ⟨l,v,r,hw,hv,hn⟩ :=
        locate x.sounds 1 (Nat.lt_trans (by decide : 1 < 2) (cut_long x c h))
      exact ⟨_,.inr ⟨a,l,v,r,hw,hv,hn,rfl⟩⟩
  | _ => exact ⟨_,rfl⟩

/-! Exact enumeration and a bound independent of token lengths. -/

def Derivation (x : Input) (e : Ending) (y : Tape) :=
  Selected x e ∧ Support x e y

def derive (x : Input) :=
  (choose x).flatMap fun e => (prepare x e).map fun y => (e,y)

-- connects: Panini.Certified.Comparisons | Panini.Certified.Diminutives | derive_iff | Resolve competing designations, size exceptions and compassionate options on the same host and certify each selected suffix together with its actual support after internal insertion, loss or truncation.
theorem derive_iff (x : Input) (e : Ending) (y : Tape) :
    (e,y) ∈ derive x ↔ Derivation x e y := by
  simp only [derive,List.mem_flatMap,List.mem_map,Prod.mk.injEq,choice_iff,Derivation]
  constructor
  · rintro ⟨a,h,b,hb,rfl,rfl⟩
    exact ⟨h,(prepared_iff _ _ _ h).mp hb⟩
  · rintro ⟨h,hy⟩
    exact ⟨e,h,y,(prepared_iff _ _ _ h).mpr hy,rfl,rfl⟩

def pass : Pass Input Ending Tape where
  accepts := Domain
  allows := Derivation
  run := derive
  checked := derive_iff
  progress x := by
    rw [choice_progress]
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨y,hy⟩ := every_choice_continues _ _ h
      exact ⟨e,y,h,hy⟩
    · rintro ⟨e,_,h,_⟩
      exact ⟨e,h⟩

theorem progress (x : Input) : Domain x ↔ derive x ≠ [] := pass.productive x

private theorem gated_length {α : Type} (b : Bool) (xs : List α) :
    (Comparisons.gate b xs).length ≤ xs.length := by
  cases b <;> simp [Comparisons.gate]

private theorem gate_singleton {α : Type} (b : Bool) (a : α) :
    (Comparisons.gate b [a]).length ≤ 1 := gated_length b [a]

private theorem gate_option {α : Type} (b : Bool) (a : Option α) :
    (Comparisons.gate b a.toList).length ≤ 1 := by
  cases a <;> cases b <;> simp [Comparisons.gate]

theorem support_bound (x : Input) (e : Ending) : (prepare x e).length ≤ 1 := by
  cases e with
  | clip c =>
    simp only [prepare,trim]
    split
    · exact gate_option _ _
    · rw [List.length_map]
      exact gate_singleton _ _
  | akac =>
    simp only [prepare,internal]
    split <;> exact gate_option _ _
  | kan => simp only [prepare]; split <;> exact Nat.le_refl 1
  | _ => exact Nat.le_refl 1

theorem one_support (x : Input) (e : Ending) (h : e ∈ choose x) :
    ∃ y, (e,y) ∈ derive x ∧ ∀ z, (e,z) ∈ derive x → z = y := by
  have k := (choice_iff x e).mp h
  obtain ⟨y,hy⟩ := every_choice_continues x e k
  refine ⟨y,(derive_iff _ _ _).mpr ⟨k,hy⟩,?_⟩
  intro z hz
  have p := (prepared_iff _ _ y k).mpr hy
  have q := (prepared_iff _ _ z k).mpr ((derive_iff _ _ _).mp hz).2
  have b := support_bound x e
  generalize prepare x e = ys at p q b
  cases ys with
  | nil => simp at p
  | cons a l =>
    cases l with
    | nil => exact (List.mem_singleton.mp q).trans (List.mem_singleton.mp p).symm
    | cons _ _ => simp at b

theorem choice_bound (x : Input) : (choose x).length ≤ 7 := by
  have loose : (menu x).length ≤ 7 := by
    unfold menu
    rw [List.length_cons,List.length_append,List.length_map]
    apply Nat.succ_le_succ
    exact Nat.add_le_add (List.length_filter_le _ _) (gate_singleton _ _)
  have tight : (special x).length ≤ 4 := by
    simp only [special,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (gate_singleton _ _)
      (gate_singleton _ _)) (gate_singleton _ _)) (gate_singleton _ _)
  unfold choose
  split
  · split
    · exact loose
    · exact Nat.le_trans tight (by decide)
  · decide

/-- The only unbounded recursions scan finite token lists. A fixed
five-suffix filter and four mandatory candidates suffice for selection.
Each further scan produces at most one support per selected suffix. -/
theorem bound (x : Input) : (derive x).length ≤ 7 := by
  refine Nat.le_trans ?_ (choice_bound x)
  unfold derive
  induction choose x with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (support_bound _ _)

/-! Controls compare outputs on the same material, changing a single
piece of evidence or asking for a plausible but displaced analysis. -/

def name (a b : String) : Input := { first := a, rest := b, host := .personName }

theorem normal_and_exception :
    derive (name "deva" "datta") =
      [(.ka,tape "devadatta"),(.clip .thac,tape "deva"),
       (.clip .ghan,tape "deva"),(.clip .ilac,tape "deva")] ∧
    (.clip .ghan,tape "aryama") ∈ derive (name "aryaman" "datta") ∧
    (.clip .ghan,tape "arya") ∉ derive (name "aryaman" "datta") ∧
    (.clip .ghan,tape "aryaman") ∉ derive (name "aryaman" "datta") := by decide

theorem segmentation :
    (.clip .adac,tape "upa") ∈ derive (name "upa" "gupta") ∧
    (.clip .adac,tape "upa") ∉ derive (name "upagupta" "") ∧
    (.clip .ilac,tape "upa") ∈ derive (name "upagupta" "") ∧
    derive (name "upa" "") = [(.ka,tape "upa")] := by decide

theorem host_and_cause :
    derive { first := "dhik", host := .indeclinable, intent := .speech (.disparage true) } =
      [(.akac,tape "dhakid")] ∧
    derive { first := "aśva", intent := .speech (.disparage true) } = [(.kan,tape "aśva")] ∧
    derive { first := "aśva", intent := .speech (.disparage false) } = [(.ka,tape "aśva")] ∧
    derive { first := "aśva", intent := .speech (.knowledge true true) } = [] ∧
    derive { first := "kt", host := .pronoun, intent := .speech (.disparage true) } = [] := by
  decide

theorem lexical_origin :
    derive { name "siṃha" "" with origin := .classTerm } =
      [(.ka,tape "siṃha"),(.kan,tape "siṃha")] ∧
    derive (name "siṃha" "ajina") = [(.kan,tape "siṃha")] ∧
    derive { name "siṃha" "ajina" with intent := .speech (.compassion (.instrument .force)) } =
      [] ∧
    (.kan,tape "siṃha") ∉ derive
      { name "siṃha" "ajina" with intent := .speech (.compassion (.instrument .gift)) } := by
  decide

theorem scale_controls :
    derive { first := "pacati", host := .finite, intent := .measure .amount 1 2 none } =
      [(.akac,tape "pacataki")] ∧
    derive { first := "pacati", host := .finite, intent := .measure .length 1 2 none } = [] ∧
    derive { first := "kuṭī", intent := .measure .length 1 2 none } = [(.ra,tape "kuṭī")] ∧
    derive { first := "kuṭī", intent := .measure .amount 1 2 none } = [(.ka,tape "kuṭī")] ∧
    derive { first := "kuṭī", intent := .measure .length 2 2 none } = [] ∧
    derive { first := "daṇḍa", intent := .measure .length 1 2 (some .length) } =
      [(.kan,tape "daṇḍa")] ∧
    derive { first := "daṇḍa", intent := .measure .length 1 2 (some .other) } =
      [(.ka,tape "daṇḍa")] := by decide

end Panini.Whole.ShortName
