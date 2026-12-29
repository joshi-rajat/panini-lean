import Panini.Derivation.AffixSurvival
import Panini.Derivation.ItAugment
import Panini.Grammar.Perfect
import Panini.Batch.B033
import Panini.Batch.B055
import Panini.Batch.B056
import Panini.Batch.B158

/-!
# What a finite verb tells us about time, hope and non-occurrence

The witness throughout is ordinary unprefixed bhū, third singular active,
in the sense of becoming or occurring. Read words in isolation, with
no accent, external sandhi, optional final voicing, māṅ or Vedic usage.
Take bhū as seṭ for the two future markers, the ordinary potential for
liṅ and witnessed events for the remote past. The perfect is a negative
control. A change in the temporal interpretation cannot change the root,
number, voice, or person. These are generated applications of the rules,
not quotations of whole example sentences.

Kāśikā on 3.3.131–143, 152 and 156
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
Nyāsa on the two overrides of 132
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.133.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.134.htm
The day/night exclusions and exclusive upper bound of the optional range
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.137.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.141.htm
Paradigm for checking the isolated forms
https://sanskrit.uohyd.ac.in/cgi-bin/SKT/sktconjug?c=1&lex=MW&q=bhuu%231
-/

namespace Panini.Derivation.NearTime

open Panini.Batch Panini.Grammar
open B055 (Lakara Direction)

abbrev Body := List Char

def showWord (xs : Body) : String :=
  AffixSurvival.iast (xs.map fun x => if x = 'z' then 'ṣ' else x)

def theme : List Body :=
  (B035.vikarana .bhvadi "bhū" none .ordinary (.sarva .kartari)).flatMap
    fun st => if st.sign = .shap then B175.forms "BU".toList .simple B175.sap else []

def finite (past : Option B154.Lakara) (stem : Body) : String :=
  let form := stem ++ (AffixSurvival.ending past.isSome).text
  match past, form with
  | some l, c :: cs => showWord (B154.augment .ordinary false l c cs).1
  | _, _ => showWord form

/-- Only a + i after y loss before t. No general sandhi procedure. -/
def potential (stem : Body) : Option String :=
  let ending := (B062.ling .potential .para .prathama .sg).sounds.map ItAugment.code
  match stem.reverse, B168.processEnding stem .optative ending with
  | 'a' :: xs, ['i','y','t'] =>
    let glide := (B126.glideResidue (.p .y) [.p .t]).map (fun x => B165.letter x.radical)
    some (showWord (xs.reverse ++ ['e'] ++ glide ++ ['t']))
  | _, _ => none

/-- Only the two selected ārdhadhātuka hosts. The iṭ decision concerns
the original host. Its onset then controls both o → av and s → ṣ. -/
def addHost (host : Body) : List Body :=
  let aug := B166.usualIt .ardha (host.map String.singleton)
  match ItAugment.retroflex 'U' (ItAugment.insert aug ++ host) with
  | c :: cs => B175.forms "BU".toList .simple {kind := .ardha, first := c, rest := cs}
  | [] => []

def future (l : B033.Lakara) : List String :=
  match B033.future (B033.root "BU") l with
  | some (.add _ .sya) =>
    (addHost "sya".toList).map (finite (if l = .lfN then some .lrn else none))
  | some (.add _ .tAsi) =>
    match B031.lut ⟨.parasmai, .third, .sg⟩ with
    | .da => (addHost "tAs".toList).map fun stem =>
        showWord (B158.ditEdit true stem ++ ['A'])
    | _ => []
  | _ => []

def spell : Lakara → List String
  | .laT => theme.map (finite none)
  | .laN => theme.map (finite (some .lan))
  | .liN => theme.filterMap potential
  | .lRT => future .lfT
  | .lRN => future .lfN
  | .luT => future .luT
  | .luN => AffixSurvival.forms (.aorist .bhu)
  | .liT => Perfect.forms .bhu .sg

/-- Independent check data used in proofs and for reading a word. -/
def witness : Lakara → String
  | .laT => "bhavati"
  | .laN => "abhavat"
  | .liN => "bhavet"
  | .lRT => "bhaviṣyati"
  | .lRN => "abhaviṣyat"
  | .luT => "bhavitā"
  | .luN => "abhūt"
  | .liT => "babhūva"

-- connects: Panini.Batch.B033 | Panini.Batch.B154 | spelling | The same sya host leads to distinct augmented and unaugmented words.
-- connects: Panini.Batch.B166 | Panini.Batch.B175 | spelling | The onset supplied by iṭ controls the o to av seam in both future hosts.
-- connects: Panini.Batch.B035 | Panini.Batch.B168 | spelling | Śap supplies the short final a before the optative ending of bhū.
theorem spelling (l : Lakara) : spell l = [witness l] := by
  cases l <;> rfl

/-! ## A common selector and inverse

Each input specifies one construction. Competing unstated readings
are handled by supplying multiple inputs. The last two constructors
project a particular licensed clause only, so an empty answer there
means no application of *that construction*.

A same-day event has a separately assessed closeness to the present.
A remote event is outside today. Gap counts intervening events of
the same kind, with none for no comparison, and is independent of
closeness to the present. For a division the cut is the first index
of the later part and the end limit is given separately. The two
flags in a time division refer to the whole and the part being
specified in days or nights, not to their numerical duration.

For prospect, only the relevant upapadas in B055's IAST lexicon are
scanned. For assurance, B056's particle is supplied in Devanagari.
Non-occurrence is independent evidence of a failed action, not bare
negation. In a causal pair it concerns the pair as a whole and we
model only the two prospective positions as in B056.causal.
-/

inductive Scene where
  | today (d : Direction) (close : Bool)
  | prospect (words : List String) (implied later : Bool)
  | remote (d : Direction) (continuous : Bool) (gap : Option Nat)
      (part : Option B055.Division)
  | censure (d : Direction) (otherDay failed : Bool)
  | emphasis (d : Direction) (failed : Bool) (word : String) (sense : B056.Reading)
  | causal (prospective : List Nat) (edge : Nat × Nat) (atClause : Nat) (failed : Bool)
  deriving DecidableEq, Repr

def mood : B056.Form → Option Lakara
  | .lin => some .liN
  | .lrt => some .lRT
  | _ => none

/-- Never generate lṛṅ from an empty menu or an unrelated verbal position. -/
def transfer (d : Direction) (failed : Bool) (source : Nat) (options : List B056.Form) :
    List Lakara :=
  let ls := options.filterMap mood
  if .liN ∈ ls then B055.applyFailure d failed source ls else ls

def choose : Scene → List Lakara
  | .today d c => B055.near d c
  | .prospect ws i day => B055.prospect ws i day
  | .remote d cont gap x => B055.distant d cont gap x
  | .censure d day f => B055.utterance d day f .reproach .katham
  | .emphasis d f w s => transfer d f 152 (B056.emphatic w s)
  | .causal ps pair i f => transfer .future f 156 (B056.causal ps.contains pair i)

def forms (s : Scene) : List String := (choose s).flatMap spell

def decode (w : String) : Option Lakara :=
  ([.laT, .laN, .liN, .lRT, .lRN, .luT, .luN, .liT] : List Lakara).find?
    fun l => witness l == w

theorem read_back (l : Lakara) : decode (witness l) = some l := by cases l <;> rfl

theorem decode_iff (l : Lakara) (w : String) : decode w = some l ↔ witness l = w :=
  ⟨fun h => eq_of_beq (List.find?_some (p := fun t => witness t == w) h), by rintro rfl; exact read_back l⟩

theorem spell_all (ls : List Lakara) : ls.flatMap spell = ls.map witness := by
  induction ls with
  | nil => rfl
  | cons l tail ih => simp [spelling, ih]

theorem roundtrip (s : Scene) : (forms s).filterMap decode = choose s := by
  rw [forms, spell_all, List.filterMap_map, show decode ∘ witness = some from funext read_back,
    List.filterMap_some]

theorem same_alternatives (s t : Scene) : forms s = forms t ↔ choose s = choose t := by
  constructor
  · intro h
    rw [← roundtrip s, ← roundtrip t, h]
  · intro h
    rw [forms, forms, h]

def readings (scenes : List Scene) (word : String) : List Scene :=
  match decode word with
  | none => []
  | some l => scenes.filter fun s => (choose s).contains l

theorem readings_iff (ss : List Scene) (s : Scene) (w : String) :
    s ∈ readings ss w ↔ s ∈ ss ∧ w ∈ forms s := by
  rw [forms, spell_all, List.mem_map]
  simp only [← decode_iff]
  cases h : decode w <;> simp [readings, h]

theorem hear (s : Scene) (l : Lakara) : witness l ∈ forms s ↔ l ∈ choose s := by
  rw [forms, spell_all, List.mem_map]
  simp only [← decode_iff, read_back, Option.some.injEq]
  simp

/-! ## What two directions can have in common -/

-- coverage: 3.3.131 | both_directions | Among these same-day past and future readings the shared word exists exactly when both qualify for the present transfer.
theorem both_directions (p f : Bool) (w : String) :
    w ∈ forms (.today .past p) ∧ w ∈ forms (.today .future f) ↔
      p = true ∧ f = true ∧ w = "bhavati" := by
  have h (d : Direction) (c : Bool) :
      w ∈ forms (.today d c) ↔
        w = witness (B055.baseline d false) ∨ (c = true ∧ w = "bhavati") := by
    cases c <;> simp [forms, choose, B055.near, spelling, witness]
  rw [h, h]
  constructor
  · rintro ⟨rfl | ⟨hp,rfl⟩, hf⟩ <;> simp_all [B055.baseline, witness]
  · rintro ⟨hp, hf, rfl⟩
    exact ⟨.inr ⟨hp,rfl⟩, .inr ⟨hf,rfl⟩⟩

-- coverage: 3.3.132 | prospective_past | Exactly the unrestricted implicit hope admits both the aorist and the present. Neither imperfect nor perfect is transferred.
-- connects: Panini.Derivation.AffixSurvival | Panini.Grammar.Perfect | prospective_past | The direct aorist abhūt can describe a hope, whereas the perfect babhūva cannot.
theorem prospective_past (ws : List String) (i day : Bool) :
    let out := forms (.prospect ws i day)
    ("abhūt" ∈ out ↔ i = true ∧ B055.voiced ws = false ∧ B055.speedy ws = false) ∧
    ("bhavati" ∈ out ↔ "abhūt" ∈ out) ∧
    "abhavat" ∉ out ∧ "babhūva" ∉ out := by
  simp only [forms, spell_all, choose, B055.prospect]
  cases B055.voiced ws <;> cases B055.speedy ws <;> cases i <;> cases day <;> decide

-- coverage: 3.3.133 | future_override | A future beyond today changes from bhavitā to bhaviṣyati exactly with the speed cue plus implied hope, unless hope is voiced.
-- coverage: 3.3.134 | future_override | Either of the two explicit hope verbs selects bhavet even if another word urges speed.
theorem future_override (ws : List String) (i : Bool) :
    let out := forms (.prospect ws i true)
    ("bhavet" ∈ out ↔ "āśaṃse" ∈ ws ∨ "avakalpaye" ∈ ws) ∧
    ("bhaviṣyati" ∈ out ↔ B055.voiced ws = false ∧ i = true ∧ B055.speedy ws = true) ∧
    ("bhavitā" ∈ out ↔ B055.voiced ws = false ∧ (i = false ∨ B055.speedy ws = false)) := by
  constructor
  · exact (hear (.prospect ws i true) .liN).trans (B055.explicit_hope_iff ws i true)
  · simp only [forms, spell_all, choose, B055.prospect]
    cases B055.voiced ws <;> cases B055.speedy ws <;> cases i <;> decide

/-- The entire common vocabulary, including when the hope concerns
a different day. An imminent future is not required here. -/
theorem past_or_hope (ws : List String) (i day close : Bool) (w : String) :
    w ∈ forms (.today .past close) ∧ w ∈ forms (.prospect ws i day) ↔
      i = true ∧ B055.voiced ws = false ∧ B055.speedy ws = false ∧
      (w = "abhūt" ∨ (close = true ∧ w = "bhavati")) := by
  have h : w ∈ forms (.today .past close) ↔
      w = "abhūt" ∨ (close = true ∧ w = "bhavati") := by
    cases close <;> simp [forms, spell_all, choose, B055.near, B055.baseline, spelling, witness]
  obtain ⟨ha,hb,_⟩ := prospective_past ws i day
  rw [h]
  constructor
  · rintro ⟨hw, hmem⟩
    refine ⟨?_, ?_, ?_, hw⟩ <;>
      rcases hw with rfl | ⟨_, rfl⟩ <;> simp_all
  · rintro ⟨hi,hv,hs,hw⟩
    refine ⟨hw, ?_⟩
    rcases hw with rfl | ⟨_, rfl⟩
    · exact ha.mpr ⟨hi, hv, hs⟩
    · exact hb.mpr (ha.mpr ⟨hi, hv, hs⟩)

/-! ## Remote readings and location within a division -/

-- coverage: 3.3.135 | remote_past | An isolated abhūt can be remote under continuity or adjacency of like recurrences. Neither yields a transferred present.
theorem remote_past (cont : Bool) (gap : Option Nat) (part : Option B055.Division) :
    forms (.remote .past cont gap part) =
      if cont = true ∨ gap = some 0 then ["abhūt"] else ["abhavat"] := by
  simp only [forms, choose, B055.distant]
  split <;> rfl

/-- A bound must be stated for the whole. Only time subdivisions which
mention days or nights are disqualified by the two unit flags. -/
def qualifies (x : B055.Division) : Bool :=
  x.explicitLimit && (x.domain == .route || x.domain == .time false false)

def early (x : B055.Division) : Bool := qualifies x && decide (x.position < x.cut)

def lateTime (x : B055.Division) : Bool :=
  x.explicitLimit && x.domain == .time false false && decide (x.cut ≤ x.position)

theorem divided (x : B055.Division) :
    (B055.dividedFuture x).map witness =
      if early x then ["bhaviṣyati"]
      else if lateTime x then ["bhaviṣyati","bhavitā"]
      else ["bhavitā"] := by
  rcases x with ⟨dom,lim,i,k⟩
  have h : k ≤ i ↔ ¬ i < k := Nat.not_lt.symm
  cases dom with
  | route =>
    cases lim <;> simp [B055.dividedFuture, early, lateTime, qualifies, witness] <;>
      split <;> rfl
  | time whole part =>
    cases lim <;> cases whole <;> cases part <;> by_cases hk : i < k <;>
      simp [B055.dividedFuture, early, lateTime, qualifies, witness, h, hk]

-- coverage: 3.3.136 | remote_future | On a future route with no independent suppression a stated limit and an early position are jointly necessary to lose bhavitā.
-- coverage: 3.3.137 | remote_future | Early time division has the route effect only if neither unit is specified in days or nights.
-- coverage: 3.3.138 | remote_future | With arbitrary gap and continuity the late time option applies only when the independent suppression has not already forced bhaviṣyati.
theorem remote_future (cont : Bool) (gap : Option Nat) (x : B055.Division) :
    let out := forms (.remote .future cont gap (some x))
    ("bhavitā" ∈ out ↔ cont = false ∧ gap ≠ some 0 ∧ early x = false) ∧
    ("bhaviṣyati" ∈ out ↔ cont = true ∨ gap = some 0 ∨ early x = true ∨ lateTime x = true) := by
  simp only [forms, spell_all, choose, B055.distant]
  by_cases hg : gap = some 0 <;> cases cont <;>
    simp [hg, B055.baseline, witness, divided] <;>
    cases early x <;> cases lateTime x <;> decide

theorem both_futures (cont : Bool) (gap : Option Nat) (x : B055.Division) :
    let out := forms (.remote .future cont gap (some x))
    "bhavitā" ∈ out ∧ "bhaviṣyati" ∈ out ↔
      cont = false ∧ gap ≠ some 0 ∧ x.explicitLimit = true ∧
        x.domain = .time false false ∧ x.cut ≤ x.position := by
  dsimp only
  rw [(remote_future cont gap x).1, (remote_future cont gap x).2]
  constructor
  · rintro ⟨⟨hc, hg, he⟩, h⟩
    refine ⟨hc, hg, ?_⟩
    simp [hc,hg,he,lateTime,and_assoc] at h
    exact h
  · rintro ⟨hc,hg,hl,hd,hk⟩
    simp [hc,hg,early,lateTime,hl,hd,hk,Nat.not_lt.mpr hk]

/-! ## Non-occurrence and the limit of optional substitution

The past katham example at 3.3.141 retains the prior choice. For the
other direction and for the boundary itself, see Kāśikā at 143 and
152. The causal example at 156 explicitly contrasts non-occurrence.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.143.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.152.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.156.htm
-/

-- coverage: 3.3.139 | causal_forms | Failure replaces both ordinary choices at each prospective endpoint, never at an unrelated position.
-- coverage: 3.3.156 | causal_forms | In the absence of failure both prospective positions license bhavet and bhaviṣyati.
-- connects: Panini.Batch.B056 | Panini.Batch.B055 | causal_forms | Only liṅ-eligible endpoints of the causal link can undergo the future non-occurrence rule.
theorem causal_forms (ps : List Nat) (a b i : Nat) (f : Bool) :
    forms (.causal ps (a,b) i f) =
      if a ∈ ps ∧ b ∈ ps ∧ (i = a ∨ i = b) then
        if f then ["abhaviṣyat"] else ["bhavet","bhaviṣyati"]
      else [] := by
  simp only [forms, spell_all, choose, B056.causal, List.contains_iff_mem]
  by_cases ha : a ∈ ps <;> by_cases hb : b ∈ ps <;>
    by_cases hi : i = a ∨ i = b <;> simp [ha,hb,hi] <;> cases f <;> rfl

-- coverage: 3.3.140 | assurance_forms | With the affirmative sense non-occurrence leaves only the conditional even for a past reading.
-- coverage: 3.3.152 | assurance_forms | Asking a question or concealing excludes the affirmative liṅ and its conditional successor from this construction.
-- connects: Panini.Batch.B056 | Panini.Batch.B055 | assurance_forms | Uta and api in the affirmative reading lie exactly at the excluded upper endpoint for optional past substitution.
theorem assurance_forms (d : Direction) (f : Bool) (w : String) (s : B056.Reading) :
    forms (.emphasis d f w s) =
      if (w = "उत" ∨ w = "अपि") ∧ s = .assurance then
        if f then ["abhaviṣyat"] else ["bhavet"]
      else [] := by
  simp only [forms, spell_all, choose, B056.emphatic, List.mem_cons, List.not_mem_nil,
    or_false]
  split <;> cases d <;> cases f <;> rfl

-- coverage: 3.3.141 | censure_forms | In past censure with katham failure adds abhaviṣyat without suppressing the earlier choices. It replaces them in future censure.
-- coverage: 3.3.143 | censure_forms | Ordinary katham censure retains the day-sensitive finite option with bhavet and bhavati in this register.
theorem censure_forms (d : Direction) (day f : Bool) :
    let normal := ["bhavet","bhavati",witness (B055.baseline d day)]
    forms (.censure d day f) =
      if f then if d = .past then "abhaviṣyat" :: normal else ["abhaviṣyat"]
      else normal := by
  cases d <;> cases day <;> cases f <;> rfl

/-- Independent facts required of a conditional reading. -/
def relevantFailure : Scene → Prop
  | .censure _ _ f => f = true
  | .emphasis _ f w s => f = true ∧ (w = "उत" ∨ w = "अपि") ∧ s = .assurance
  | .causal ps (a,b) i f => f = true ∧ a ∈ ps ∧ b ∈ ps ∧ (i = a ∨ i = b)
  | _ => False

private theorem temporal_exclusion (d : Direction) (c : Bool) (g : Option Nat)
    (x : Option B055.Division) :
    "abhaviṣyat" ∉ forms (.remote d c g x) := by
  cases d with
  | past => rw [remote_past]; split <;> decide
  | future =>
    simp only [forms, spell_all, choose, B055.distant]
    cases x with
    | none => split <;> decide
    | some x =>
      split
      · decide
      · rw [divided]
        split <;> first | decide | split <;> decide

theorem conditional_iff (s : Scene) : "abhaviṣyat" ∈ forms s ↔ relevantFailure s := by
  cases s with
  | today d c => cases d <;> cases c <;> exact iff_of_false (by decide) id
  | remote d c g x => exact iff_of_false (temporal_exclusion d c g x) id
  | prospect ws i day =>
    simp only [forms, spell_all, choose, B055.prospect, relevantFailure]
    cases B055.voiced ws <;> cases B055.speedy ws <;> cases i <;> cases day <;> decide
  | censure d day f =>
    rw [censure_forms]
    cases d <;> cases day <;> cases f <;> simp [relevantFailure, B055.baseline, witness]
  | emphasis d f w sense =>
    rw [assurance_forms]
    split <;> cases f <;> simp_all [relevantFailure]
  | causal ps pair i f =>
    rcases pair with ⟨a,b⟩
    rw [causal_forms]
    split <;> cases f <;> simp_all [relevantFailure]

/-- The conditional alone cannot determine the direction. The additional
availability of an optative resolves both the construction and direction. -/
theorem surviving_optative (s : Scene) :
    "abhaviṣyat" ∈ forms s ∧ "bhavet" ∈ forms s ↔
      ∃ day, s = .censure .past day true := by
  rw [conditional_iff]
  constructor
  · rintro ⟨hf,hw⟩
    cases s with
    | today | prospect | remote => contradiction
    | censure d day f =>
      change f = true at hf
      subst f
      cases d with
      | past => exact ⟨day,rfl⟩
      | future => simp [censure_forms] at hw
    | emphasis d f w sense =>
      obtain ⟨hr,hp,hs⟩ := hf
      simp [assurance_forms,hr,hp,hs] at hw
    | causal ps pair i f =>
      rcases pair with ⟨a,b⟩
      obtain ⟨hr,ha,hb,hi⟩ := hf
      simp [causal_forms,hr,ha,hb,hi] at hw
  · rintro ⟨day,rfl⟩
    simp [relevantFailure,censure_forms]

/-- The same word can be licensed by both directions and by separate
positions of a causal pair. Filtering preserves order and rejects the
unrelated clause and the non-affirmative reading of the same particle. -/
theorem conditional_readings (day : Bool) :
    readings [.censure .past day true, .emphasis .past true "अपि" .question,
      .causal [2,5] (2,5) 2 true, .causal [2,5] (2,5) 3 true,
      .causal [2,5] (2,5) 5 true, .emphasis .future true "अपि" .assurance]
      "abhaviṣyat" =
    [.censure .past day true, .causal [2,5] (2,5) 2 true,
      .causal [2,5] (2,5) 5 true, .emphasis .future true "अपि" .assurance] := by
  cases day <;> rfl

theorem reading_contrasts :
    readings [.today .past false, .today .future true, .prospect [] true true,
        .prospect ["āśu"] true true, .remote .past false (some 0) none] "abhūt" =
      [.today .past false, .prospect [] true true, .remote .past false (some 0) none] ∧
    forms (.prospect ["āśu"] true true) = ["bhaviṣyati"] ∧
    forms (.prospect ["āśu","avakalpaye"] true true) = ["bhavet"] ∧
    forms (.prospect ["āśu"] false true) = ["bhavitā"] ∧
    forms (.remote .future false (some 2) (some ⟨.time false false,true,3,3⟩)) =
      ["bhaviṣyati","bhavitā"] ∧
    forms (.remote .future false (some 2) (some ⟨.time false true,true,3,3⟩)) =
      ["bhavitā"] ∧
    forms (.remote .future false (some 0) (some ⟨.time false false,true,3,3⟩)) =
      ["bhaviṣyati"] ∧
    forms (.causal [1] (1,2) 1 true) = [] ∧ decode "bhavataḥ" = none := by
  repeat' first | constructor | rfl

end Panini.Derivation.NearTime
