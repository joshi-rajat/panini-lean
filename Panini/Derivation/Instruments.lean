import Panini.Batch.B008
import Panini.Batch.B027
import Panini.Batch.B044
import Panini.Batch.B048
import Panini.Batch.B065
import Panini.Batch.B175
import Panini.Batch.B187
import Panini.Batch.B200
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction

/-!
# What noun forms and their dependents reveal, 3.2.179–188

These computations follow the Kāśikā examples and the lexical distinctions
of B048. Roles describe what the derivative denotes. A means in 3.2.182 is
itself the noun under construction, not a dependent in the instrumental.
The two pū roots are kept apart throughout. We use the ordered reading
at 3.2.186, not the other interpretation reported by the Tattvabodhinī.
Citations give nominative singular words at pause, without accent or
external sandhi. Predications, names and senses are input analyses.

* https://vedicreader.com/v/s/3.2.179
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.180.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.181.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.182.htm
* https://ashtadhyayi.github.io/sutra-details/?sutra=3.2.183
* https://ashtadhyayi.com/sutraani/3/2/184
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.185.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.186.htm
-/

namespace Panini.Derivation.Instruments
open Panini.Batch Panini.Grammar

/-! ## bhū, names and the surety

We assume masculine singular usage here. B048 supplies the stem after
loss of kvip or the distinct short-u outcome of ḍu. Both forms take the
ordinary final s.
-/

def bhu (p : String) (u : B048.BhuUse) : List String :=
  (B048.bhuForms p u).flatMap (fun x => Paradigm.pause (x.2 ++ "s"))

theorem at_pause (b : String) : Paradigm.pause (b ++ "s") = [b ++ "ḥ"] := by
  simp [Paradigm.pause]
  rfl

theorem bhu_domain (p : String) (u : B048.BhuUse) (s : String) :
    s ∈ bhu p u ↔
      ((u = .name ∨ (p = "prati" ∧ u = .surety)) ∧ s = p ++ "bhūḥ") ∨
      ((u = .ordinary ∧ p ∈ ["vi", "pra", "sam"]) ∧ s = p ++ "bhuḥ") := by
  have aff (a : B048.Affix) (b : String) (h : (a, b) ∈ B048.bhuForms p u) :
      a = .kvip ∨ a = .du := by
    simp [B048.bhuForms] at h
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  simp only [bhu, List.mem_flatMap, at_pause, List.mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    rcases aff a b h with rfl | rfl
    · obtain ⟨ok, rfl⟩ := (B048.bhu_long_iff ..).mp h
      exact Or.inl ⟨ok, by simp [String.append_assoc]⟩
    · obtain ⟨ok, rfl⟩ := (B048.bhu_short_iff ..).mp h
      exact Or.inr ⟨ok, by simp [String.append_assoc]⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(.kvip, _), (B048.bhu_long_iff ..).mpr ⟨h, rfl⟩, by simp [String.append_assoc]⟩
    · exact ⟨(.du, _), (B048.bhu_short_iff ..).mpr ⟨h, rfl⟩, by simp [String.append_assoc]⟩

-- coverage: 3.2.179 | bhu_recover | With a supplied preverb, ū before visarga recovers a name or prati in its surety reading.
-- coverage: 3.2.180 | bhu_recover | Short u recovers the ordinary reading with vi, pra or sam.
-- connects: Panini.Batch.B048 | Panini.Grammar.Paradigm | bhu_recover | The kvip and ḍu contrast survives the s to visarga change at pause.
theorem bhu_recover (p : String) (u : B048.BhuUse) :
    (p ++ "bhūḥ" ∈ bhu p u ↔ u = .name ∨ (p = "prati" ∧ u = .surety)) ∧
    (p ++ "bhuḥ" ∈ bhu p u ↔ u = .ordinary ∧ p ∈ ["vi", "pra", "sam"]) := by
  have h : p ++ "bhūḥ" ≠ p ++ "bhuḥ" := by
    intro e
    have bad := congrArg (fun s : String => s.data.reverse.take 2) e
    simp at bad
  simp [bhu_domain, h, Ne.symm h]

theorem bhu_examples :
    bhu "vi" .ordinary = ["vibhuḥ"] ∧ bhu "vi" .name = ["vibhūḥ"] ∧
    bhu "pra" .ordinary = ["prabhuḥ"] ∧ bhu "sam" .ordinary = ["sambhuḥ"] ∧
    bhu "prati" .surety = ["pratibhūḥ"] ∧ bhu "prati" .ordinary = [] := by decide

/-! ## The two instrumental suffixes

The dental in underlying ṣ + tran is written before retroflexion
conditioned by the recited ṣ. Once the marker is lost the surviving
onset is dental. See also
https://www.premabase.com/laghu-siddhanta-kaumudi/p34/s0844/index.html .
The same analysis keeps the ṣ marker for the feminine branch.
-/

def dentalT := B008.Phone.c (.stop .dental .voiceless)

def original : B048.Affix → List B008.Phone
  | .stran => [.c .ss, dentalT, .c .r, B008.oral .a, .c (.stop .dental .nasal)]
  | .itra => [B008.oral .i, dentalT, .c .r, B008.oral .a]
  | _ => []

def pieces (a : B048.Affix) := B008.analyse (.affix false false) (original a)
def overt (a : B048.Affix) := (pieces a).flatMap B008.Piece.overt

def marker (a : B048.Affix) : Option Char :=
  if B008.Piece.marker (.c .ss) ∈ pieces a then some 'ṣ' else none

theorem affix_data :
    overt .stran = [dentalT, .c .r, B008.oral .a] ∧
    overt .itra = [B008.oral .i, dentalT, .c .r, B008.oral .a] ∧
    marker .stran = some 'ṣ' ∧ marker .itra = none := by decide


/-- Pre-grade forms in SLP1, already stripped of markers. We use the
shared dhā form for the two analyses of dhātrī. Exclude mih, daṃś,
nah with their additional sound or feminine operations from spelling.
Only the cutting dāp, mixing yu and the other senses of B048 are intended. -/
def lexical : String → Option String
  | "dheṭ" | "ḍudhāñ" => some "DA"
  | "dāp" => some "dA" | "nī" => some "nI" | "śas" => some "Sas"
  | "yu" => some "yu" | "yuj" => some "yuj" | "stu" => some "stu"
  | "tud" => some "tud" | "si" => some "si" | "sic" => some "sic" | "pat" => some "pat"
  | "ṛ" => some "f" | "lū" => some "lU" | "dhū" => some "DU" | "sū" => some "sU"
  | "khan" => some "Kan" | "sah" => some "sah" | "car" => some "car"
  | "pūṅ" | "pūñ" => some "pU"
  | _ => none

def roman (xs : List Char) : String :=
  String.join (xs.map (fun c => match c with
    | 'D' => "dh" | 'K' => "kh" | 'S' => "ś" | 'A' => "ā" | _ => String.singleton c))

def regular (r : String) (c : Char) : List Char :=
  B175.regular r.toList .simple {kind := .ardha, first := c, rest := ['r', 'a']}

/-- On the supported forms, j and c take the velar outcome. The
following t then requires devoicing of any d or g at the join. -/
def beforeTra (r : String) : Option String := do
  let left := regular r 't'
  let last ← left.getLast?
  let stop ← (B187.finals (B187.verb r) ⟨left.dropLast, last, ['t','r','a']⟩).head?
  let c := match stop with
    | 'g' => B175.code (B200.before .velar true false .t)
    | 'd' => B175.code (B200.before .dental true false .t)
    | _ => stop
  return roman (left.dropLast ++ [c]) ++ "tr"

/-- The i of itra meets a newly formed o in lū, dhū, sū and pū.
In ṛ the full ar is already present before the same i. -/
def beforeItra (r : String) : Option String := do
  let left := B175.regular r.toList .simple
    {kind := .ardha, first := 'i', rest := ['t','r','a']}
  if left.getLast? = some 'o' then
    let j ← (VowelJunction.primary .internal .o .i).head?
    return roman left.dropLast ++ j.text ++ "tr"
  else return roman left ++ "itr"

def base (r : String) (a : B048.Affix) : Option String := do
  let key ← lexical r
  if overt a = [dentalT, .c .r, B008.oral .a] then beforeTra key
  else if overt a = [B008.oral .i, dentalT, .c .r, B008.oral .a] then beforeItra key
  else none

def inflect (a : B048.Affix) (role : B048.Role) (ref : B048.Referent)
    (b : String) : List String :=
  if role = .patient then B065.stems (B065.markedOrGaura b (marker a))
  else Paradigm.forms b (if ref = .sage then .masc else .neuter) .nom .sg

/-- Use only ordinary references for the general groups. The nonordinary
referent labels belong to the two pū roots in this sample. An empty
result may also mean an unsupported spelling. -/
def nouns (r : String) (role : B048.Role) (ref : B048.Referent := .ordinary) : List String :=
  if ref = .ordinary ∨ r ∈ B048.puGroup then
    (B048.roleAffixes r role ref).flatMap (fun a =>
      (base r a).toList.flatMap (inflect a role ref))
  else []

-- connects: Panini.Batch.B008 | Panini.Batch.B065 | feminine | Recover the ṣ marker after initial and final marker loss for feminine formation.
theorem feminine (b : String) (ref : B048.Referent) :
    inflect .stran .patient ref b = [b ++ "ī"] := by
  simp [inflect, B065.stems, affix_data, (B065.marker_and_list b none).1]
  rfl

theorem direct (b : String) :
    Paradigm.forms b .masc .nom .sg = [b ++ "aḥ"] ∧
    Paradigm.forms b .neuter .nom .sg = [b ++ "am"] := by
  unfold Paradigm.forms
  cases (Panini.Integration.Retroflex.nasalAfter b == 'R') <;> exact ⟨rfl, rfl⟩

-- connects: Panini.Batch.B175 | Panini.Batch.B187 | stop_contacts | Graded yuj and sic meet t at the velarizing boundary.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | stop_contacts | Velarization and devoicing compose at three instrumental suffix boundaries.
theorem stop_contacts :
    regular "yuj" 't' = "yoj".toList ∧
    B187.finals (B187.verb "yuj") ⟨['y','o'], 'j', "tra".toList⟩ = ['g'] ∧
    base "yuj" .stran = some "yoktr" ∧ base "tud" .stran = some "tottr" ∧
    base "sic" .stran = some "sektr" := by decide

-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | vowel_contacts | The same graded o survives before tra and expands before itra.
theorem vowel_contacts :
    regular "pU" 't' = "po".toList ∧
    base "pūṅ" .stran = some "potr" ∧ base "pūṅ" .itra = some "pavitr" ∧
    base "lū" .itra = some "lavitr" ∧ base "ṛ" .itra = some "aritr" := by decide


-- coverage: 3.2.181 | patient | Dhātrī in the two feminine patient readings, with no patient derivation from the tool roots.
-- connects: Panini.Batch.B048 | Panini.Batch.B065 | patient | The two dhā analyses reach the same feminine in ī through the ṣ marker of ṣṭran.
theorem patient (r s : String) :
    s ∈ nouns r .patient ↔ (r = "dheṭ" ∨ r = "ḍudhāñ") ∧ s = "dhātrī" := by
  simp [nouns, B048.patient_iff, feminine]
  by_cases h : r = "dheṭ" ∨ r = "ḍudhāñ"
  · have first : base "dheṭ" .stran = some "dhātr" := rfl
    have second : base "ḍudhāñ" .stran = some "dhātr" := rfl
    rcases h with rfl | rfl <;> simp [first, second, feminine]
  · simp [h]

-- coverage: 3.2.182 | ordinary | Ṣṭran instrument branch with ten regular neuters spelled and three exceptional roots left to the selector.
-- coverage: 3.2.184 | ordinary | Itra instruments from the seven ṛ-group roots, distinguished from the ṣṭran group.
-- connects: Panini.Batch.B048 | Panini.Grammar.Paradigm | ordinary | Recover affix, base and group from the ordinary neuter nominative.
theorem ordinary (r s : String) :
    s ∈ nouns r .instrument ↔
      (r ∈ B048.dapGroup ∧ ∃ b, base r .stran = some b ∧ s = b ++ "am") ∨
      (r ∈ B048.artiGroup ∧ ∃ b, base r .itra = some b ∧ s = b ++ "am") := by
  have h (a : B048.Affix) :
      a ∈ B048.roleAffixes r .instrument .ordinary ↔
        (r ∈ B048.dapGroup ∧ a = .stran) ∨ (r ∈ B048.artiGroup ∧ a = .itra) := by
    simp [B048.roleAffixes]
  simp [nouns, h, inflect, direct, or_and_right, exists_or, and_assoc]

def inventory : List (String × String) :=
  (B048.dapGroup ++ B048.artiGroup).flatMap (fun r =>
    (nouns r .instrument).map (fun word => (r, word)))

/-- Preserve both t's of pat + tra, as in the pattra spelling, see
https://jainqq.org/explore/016065/646 . The alternate patra orthography
is outside this comparison. -/
theorem inventory_exact :
    inventory =
      [("dāp","dātram"), ("nī","netram"), ("śas","śastram"), ("yu","yotram"),
       ("yuj","yoktram"), ("stu","stotram"), ("tud","tottram"), ("si","setram"),
       ("sic","sektram"), ("pat","pattram"),
       ("ṛ","aritram"), ("lū","lavitram"), ("dhū","dhavitram"), ("sū","savitram"),
       ("khan","khanitram"), ("sah","sahitram"), ("car","caritram")] := by decide

def identify (s : String) : Option String :=
  (inventory.find? (fun x => x.2 == s)).map Prod.fst

theorem identify_ordinary (r s : String) (h : s ∈ nouns r .instrument) :
    identify s = some r := by
  have belongs : r ∈ B048.dapGroup ++ B048.artiGroup := by
    rw [List.mem_append]
    exact ((ordinary r s).mp h).imp And.left And.left
  have pair : (r, s) ∈ inventory :=
    List.mem_flatMap.mpr ⟨r, belongs, List.mem_map.mpr ⟨s, h, rfl⟩⟩
  have search : ∀ entry ∈ inventory, identify entry.2 = some entry.1 := by
    unfold identify
    rw [inventory_exact]
    decide
  exact search (r, s) pair


theorem identify_iff (r s : String) :
    identify s = some r ↔ s ∈ nouns r .instrument := by
  refine ⟨?_, identify_ordinary r s⟩
  intro h
  obtain ⟨⟨r',s'⟩, found, hr⟩ := Option.map_eq_some'.mp h
  have inside := List.mem_of_find?_eq_some found
  have hs := List.find?_some found
  simp at hr hs
  subst r' s'
  simp [inventory] at inside
  exact inside.elim And.right And.right

def readings (r : String) (role : B048.Role) (s : String) : List B048.Referent :=
  [B048.Referent.ordinary, .ploughPart, .boarPart, .designation, .sage, .deity].filter
    (fun ref => decide (s ∈ nouns r role ref))

def purification : B048.Role → B048.Referent → List String
  | .instrument, .ploughPart | .instrument, .boarPart => ["potram"]
  | .instrument, .designation | .agent, .deity => ["pavitram"]
  | .instrument, .sage => ["pavitraḥ"]
  | _, _ => []

-- coverage: 3.2.183 | pu_forms | For either pū, potram requires a plough or boar part in the instrument role.
-- coverage: 3.2.185 | pu_forms | A conventional instrument designation yields pavitram rather than potram.
-- coverage: 3.2.186 | pu_forms | With the ordered pairing and example genders, the sage has pavitraḥ and the agentive deity pavitram.
-- connects: Panini.Batch.B048 | Panini.Grammar.Paradigm | pu_forms | Agent and instrument readings are separated from the illustrative masculine and neuter endings.
theorem pu_forms (r : String) (role : B048.Role) (ref : B048.Referent)
    (h : r ∈ B048.puGroup) :
    nouns r role ref = purification role ref := by
  simp [B048.puGroup] at h
  rcases h with rfl | rfl <;> cases role <;> cases ref <;> rfl

theorem recover_ref (r : String) (h : r ∈ B048.puGroup) :
    readings r .instrument "potram" = [.ploughPart, .boarPart] ∧
    readings r .instrument "pavitram" = [.designation] ∧
    readings r .agent "pavitram" = [.deity] ∧
    readings r .instrument "pavitraḥ" = [.sage] ∧
    readings r .agent "pavitraḥ" = [] := by
  simp only [readings, fun q x => pu_forms r q x h]
  decide


/-!
## Niṣṭhā and present kta

We now ask about participant marking with a participle. The instrument
in the first half of this file was the *denotation* of an instrument
noun. The instrumental below instead marks an unexpressed agent of
ordinary past patient kta. For this latter test, assume transitive
patient kta, excluding locus, agent uses and other exceptions. We test
the ñi criterion independently of transitivity, with no patient claim for
minna. We omit the additional attestations inferred from ca at 3.2.188.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.187.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
-/

/-- The reference instant is zero. An interval crossing zero is treated
as ongoing. The roots used here are in B044's residual class. -/
def time (t : B044.Window) : B048.Time :=
  if t.last < 0 then .past else if 0 < t.first then .future else .present

def kta (t : B044.Window) (sounds : List String) (s : B048.Sense) : Option B048.Time :=
  if B044.Affix.kta ∈ B044.primary t .other then some .past
  else if B048.presentKta (time t) sounds s then some .present
  else none

def now (t : B044.Window) : Prop := t.first ≤ 0 ∧ 0 ≤ t.last

def allows (xs : List String) (s : B048.Sense) : Prop :=
  B048.initialNyi xs = true ∨ s ∈ [B048.Sense.desire, .knowledge, .honour]

-- connects: Panini.Batch.B044 | Panini.Batch.B048 | time_test | The additional present interpretation never removes or duplicates the ordinary past niṣṭhā choice.
theorem time_test (t : B044.Window) (xs : List String) (s : B048.Sense) :
    (kta t xs s = some .past ↔ B044.before t 0) ∧
    (kta t xs s = some .present ↔ now t ∧ allows xs s) ∧
    (kta t xs s = none ↔ 0 < t.first ∨ now t ∧ ¬allows xs s) := by
  have ordered := t.ordered
  unfold kta
  by_cases past : t.last < 0
  · have a : t.first ≤ 0 := by omega
    have b : ¬0 ≤ t.last := by omega
    simp [B044.primary, B044.before_iff, past, now, a, b]
  · by_cases future : 0 < t.first
    · have a : ¬t.first ≤ 0 := by omega
      simp [B044.primary, B044.before_iff, past, B048.presentKta, time, future, now, a]
    · have a : t.first ≤ 0 := by omega
      have b : 0 ≤ t.last := by omega
      cases e : B048.initialNyi xs <;> cases s <;>
        simp [B044.primary, B044.before_iff, past, B048.presentKta, time, future, now, a, b, allows, e]

/-- The little phoneme alphabet of ñimidā, its unmarked remainder and
a length control. The terminal nasal ā is represented without nasalization
in B048, while B008 needs that feature to erase it. -/
inductive Token where
  | ny | i | ii | m | d | aaNasal
  deriving DecidableEq

def token : Token → String
  | .ny => "ñ" | .i => "i" | .ii => "ī" | .m => "m" | .d => "d" | .aaNasal => "ā"

def phone : Token → B008.Phone
  | .ny => .c (.stop .palatal .nasal)
  | .i => B008.oral .i | .ii => B008.oral .ii
  | .m => .c (.stop .labial .nasal) | .d => .c (.stop .dental .voiced)
  | .aaNasal => .v .aa .unspecified true

def nyi (xs : List Token) : Bool :=
  decide ((B008.analyse .root (xs.map phone)).head? =
    some (.opening (.stop .palatal .nasal) .i))

-- connects: Panini.Batch.B008 | Panini.Batch.B048 | nyi_agrees | The initial marker recognized on an unaccented taught form agrees with the ñi test before deletion.
theorem nyi_agrees (xs : List Token) : B048.initialNyi (xs.map token) = nyi xs := by
  cases xs with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => cases a <;> rfl
    | cons b rest => cases a <;> cases b <;> rfl

-- coverage: 3.2.187 | marker_present | In the absence of the sense extension, an ongoing use requires and suffices with the two-phone ñi marker.
theorem marker_present (t : B044.Window) (xs : List Token) :
    kta t (xs.map token) .other = some .present ↔ now t ∧ nyi xs = true := by
  rw [(time_test ..).2.1]
  simp [allows, nyi_agrees]

def present : B044.Window := ⟨-1, 1, 0, by decide, by decide⟩
def past : B044.Window := ⟨-2, -1, 0, by decide, by decide⟩
def future : B044.Window := ⟨1, 2, 0, by decide, by decide⟩

/-- The root and kta are both read through the marker eraser before
supplying the adjacent d and t to 8.2.42. No intervening iṭ here. -/
def minna (t : B044.Window) (xs : List Token) : List String :=
  (kta t (xs.map token) .other).toList.flatMap fun _ =>
  let left := B008.surface .root (xs.map phone)
  let right := B008.surface (.affix false false)
    [.c (.stop .velar .voiceless), dentalT, B008.oral .a]
  if left = [phone .m, phone .i, phone .d] ∧ right = [dentalT, B008.oral .a] then
    let joint := B187.nasalize (B187.participle "mid") ⟨['m','i'], 'd', ['t', 'a']⟩
    Paradigm.pause (String.mk joint.sounds ++ "s")
  else []

-- connects: Panini.Batch.B008 | Panini.Batch.B187 | marker_loss | The initial criterion must be tested before stripping. The resulting mid + ta can then undergo niṣṭhā nasalization.
theorem marker_loss :
    let r : List Token := [.ny, .i, .m, .i, .d, .aaNasal]
    let unmarked := r.drop 2
    B008.surface .root (r.map phone) = B008.surface .root (unmarked.map phone) ∧
    minna present r = ["minnaḥ"] ∧ minna past r = ["minnaḥ"] ∧
    minna future r = [] ∧ minna present unmarked = [] ∧
    minna past unmarked = ["minnaḥ"] ∧
    kta present (["ñ", "ī"] ++ unmarked.map token) .other = none := by decide


/-! ### Recovery from the inflected agent

A patient participle leaves the agent open. In this fragment the case
chosen by 2.3.67 versus 2.3.69 is enough to distinguish the two times,
even if the number of the ordinary masculine a-stem agent is unknown.
-/

def caseLabels (event : Nat) (links : List B027.Link) : B048.Time → List B027.Vibhakti
  | .past => B027.markKrt (.kta .pastPatient) ⟨event, .agent⟩ links
  | .present => B027.markKrt (.kta .presentPatient) ⟨event, .agent⟩ links
  | .future => []

def agentForm (b : String) (n : B063.Count) : B027.Vibhakti → List String
  | .instr => Paradigm.forms b .masc .instr n
  | .gen => Paradigm.forms b .masc .gen n
  | _ => []

def agentWords (t : B044.Window) (xs : List String) (s : B048.Sense)
    (event : Nat) (links : List B027.Link) (b : String) (n : B063.Count) : List String :=
  ((kta t xs s).toList.flatMap (caseLabels event links)).flatMap (agentForm b n)

-- connects: Panini.Batch.B027 | Panini.Batch.B048 | dependent | Patient kta opens its agent to different case assignments under the ordinary and extended temporal readings.
theorem dependent (t : B044.Window) (xs : List String) (s : B048.Sense)
    (event : Nat) (links : List B027.Link) (b : String) (n : B063.Count) :
    agentWords t xs s event links b n =
      match kta t xs s with
      | some .past => Paradigm.forms b .masc .instr n
      | some .present => Paradigm.forms b .masc .gen n
      | _ => [] := by
  unfold agentWords
  cases kta t xs s with
  | none => rfl
  | some a => cases a <;> simp [caseLabels, B027.present_kta, agentForm]

theorem separate (b y : String) (n k : B063.Count)
    (h : y ∈ Paradigm.forms b .masc .gen n) :
    y ∉ Paradigm.forms b .masc .instr k := by
  intro hi
  have impossible := (Paradigm.syncretism_iff b .masc .gen .instr n k).mp ⟨y, h, hi⟩
  cases n <;> cases k <;> simp [Paradigm.readings] at impossible

-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | recover_time | Any licensed agent spelling identifies present or past even across number changes for a fixed ordinary masculine a-stem.
theorem recover_time (t : B044.Window) (xs : List String) (s : B048.Sense)
    (event : Nat) (links : List B027.Link) (b y : String) (n : B063.Count)
    (h : y ∈ agentWords t xs s event links b n) :
    ((∃ k, y ∈ Paradigm.forms b .masc .gen k) ↔ now t ∧ allows xs s) ∧
    ((∃ k, y ∈ Paradigm.forms b .masc .instr k) ↔ B044.before t 0) := by
  rw [← (time_test t xs s).2.1, ← (time_test t xs s).1]
  rw [dependent] at h
  cases e : kta t xs s with
  | none => simp [e] at h
  | some a =>
    cases a with
    | future => simp [e] at h
    | present =>
      simp only [e] at h
      exact ⟨iff_of_true ⟨n, h⟩ rfl, iff_of_false
        (fun ⟨k,hk⟩ => separate b y n k h hk) (by decide)⟩
    | past =>
      simp only [e] at h
      exact ⟨iff_of_false (fun ⟨k,hk⟩ => separate b y k n hk h) (by decide),
        iff_of_true ⟨n, h⟩ rfl⟩

-- coverage: 3.2.188 | present_agent | In this non-ñi patient fragment genitive marking of an attested agent detects the ongoing desire, knowledge and honour readings.
theorem present_agent (t : B044.Window) (xs : List String) (s : B048.Sense)
    (event : Nat) (links : List B027.Link) (b y : String) (n : B063.Count)
    (plain : B048.initialNyi xs = false)
    (h : y ∈ Paradigm.forms b .masc .gen n) :
    y ∈ agentWords t xs s event links b n ↔
      now t ∧ (s = .desire ∨ s = .knowledge ∨ s = .honour) := by
  rw [dependent]
  have a := (time_test t xs s).2.1
  simp [allows, plain] at a
  rw [← a]
  cases kta t xs s with
  | none => simp
  | some v => cases v <;> simp [h, separate b y n n h]

/-- The allomorph preceding the final ta is supplied in this sample.
We compute the selection, agent case, both inflections and their pairing.
The entries record the three glosses of 3.2.188 and kṛ as a control. -/
inductive Patient where
  | desired | known | honoured | made
  deriving DecidableEq

def entry : Patient → List String × B048.Sense × String
  | .desired => (["m", "a", "n"], .desire, "ma")
  | .known => (["j", "ñ", "ā"], .knowledge, "jñā")
  | .honoured => (["p", "ū", "j", "a"], .honour, "pūji")
  | .made => (["k", "ṛ"], .other, "kṛ")

def pair (t : B044.Window) (p : Patient) (b : String) (n : B063.Count) :
    List (String × String) :=
  let (xs, s, left) := entry p
  (agentWords t xs s 0 [] b n).flatMap (fun agent =>
    (Paradigm.forms (left ++ "t") .masc .nom .sg).map (fun head => (agent, head)))

theorem case_controls :
    pair present .desired "dev" .sg = [("devasya", "mataḥ")] ∧
    pair past .desired "dev" .sg = [("devena", "mataḥ")] ∧
    pair present .known "dev" .du = [("devayoḥ", "jñātaḥ")] ∧
    pair past .known "dev" .du = [("devābhyām", "jñātaḥ")] ∧
    pair present .honoured "dev" .pl = [("devānām", "pūjitaḥ")] ∧
    pair past .honoured "dev" .pl = [("devaiḥ", "pūjitaḥ")] ∧
    pair present .made "dev" .sg = [] ∧
    pair past .made "dev" .sg = [("devena", "kṛtaḥ")] ∧
    pair future .honoured "dev" .sg = [] := by decide

/-- Observation of the *pair* identifies the present or past reading
even across different agent counts. The head alone need not do so. -/
theorem pairs_separated (p : Patient) (b : String) (n k : B063.Count)
    (x : String × String) (h : x ∈ pair present p b n) :
    x ∉ pair past p b k := by
  have diff (word : String) (hg : word ∈ Paradigm.forms b .masc .gen n) :
      word ∉ Paradigm.forms b .masc .instr k := separate b word n k hg
  obtain ⟨y,z⟩ := x
  obtain ⟨xs, s, left, e⟩ : ∃ xs s left, entry p = (xs, s, left) :=
    ⟨(entry p).1, (entry p).2.1, (entry p).2.2, rfl⟩
  have old : kta past xs s = some .past :=
    (time_test ..).1.mpr ((B044.before_iff ..).mpr (by decide))
  have fresh : kta present xs s ≠ some .past := by
    rw [ne_eq, (time_test ..).1, B044.before_iff]
    decide
  intro other
  simp only [pair, e, List.mem_flatMap, List.mem_map, Prod.mk.injEq, dependent, old] at h other
  obtain ⟨a, ha, z₁, _, rfl, _⟩ := h
  obtain ⟨a', ha', z₂, _, rfl, _⟩ := other
  cases w : kta present xs s with
  | none => simp [w] at ha
  | some v =>
    cases v with
    | future => simp [w] at ha
    | past => exact fresh w
    | present =>
      simp only [w] at ha
      exact diff _ ha ha'

end Panini.Derivation.Instruments

