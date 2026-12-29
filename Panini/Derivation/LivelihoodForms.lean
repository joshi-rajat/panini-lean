import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B088
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B193
import Panini.Derivation.AbstractNouns
import Panini.Grammar.Paradigm

/-!
# Earning a living, carrying something, and the result relation, 4.4.12–21

Inputs are analysed expressions. Nominal and lyap supporters use SLP1.
The marked roots are those of AbstractNouns. Outputs use unaccented IAST.
The source case is the case in the paraphrase. It is independent of the
target case. The instrumental denotes the means. The caller supplies
the sense, including a suitable use of the instrument. Both uses of
kuṭilikā in 4.4.18 share one transport reading. Two earlier headings
are sampled to test overlapping vocabulary. A lexical limit on stems
is imposed before B088 selects by meaning. No inference is made from
the spelling tri alone and the supplementary imap is omitted.

The numbered examples and lexical lists follow the Kāśikā. We take
the segmentation of dhanus in the discussion of 7.3.51. Its final s
is represented at the visarga stage before the consonant of ka.
See also the references on case and context in B088 and B089.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://www.ashtadhyayi.com/padamanjari/28?scroll=padamanjari-73051
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.39.htm
-/

namespace Panini.Derivation.LivelihoodForms

open Batch Grammar Integration
open AbstractNouns (Marked)

inductive Reading where
  | living | carrying | result | carati | crossing
  deriving Repr, DecidableEq

inductive Base where
  | noun (slp : String)
  | lyap (slp : String)
  | marked (r : Marked)
  deriving Repr, DecidableEq

structure Query where
  reading : Reading
  base : Base
  source : B089.Source := .instr
  deriving Repr, DecidableEq

def noun (m : Reading) (s : String) : Query := ⟨m,.noun s,.instr⟩

def Reading.heading : Reading → B088.Sense
  | .living => .livelihood
  | .carrying => .transports
  | .result => .broughtAbout
  | .carati => .carati
  | .crossing => .crosses

def lexical : List String :=
  ["vetana","DanurdaRqa","Danus","daRqa","jAla","AyuDa",
   "utsaNga","uqupa","BastrA","Barawa","vivaDa","vIvaDa","kuwilikA",
   "akzadyUta","jAnuprahfta"] ++ B088.trade

def shortList (m : Reading) (s : String) : Bool :=
  match m with
  | .carati => s == "jAla"
  | .crossing => s == "uqupa"
  | _ => lexical.contains s

def earlier (q : Query) : List B088.Affix :=
  match q.base with
  | .noun s =>
    if shortList q.reading s then
      B088.select q.reading.heading s (if q.source = .instr then .instrument else .otherCase)
    else []
  | _ => []

/-- The root path uses the actual marker scan and the edits before tri.
In the ordinary noun branch 4.4.19 still has its own separate list. -/
def means : Base → Option B089.Means
  | .noun s => (Phonemes.slpToIAST? s).map .nominal
  | .lyap s => (Phonemes.slpToIAST? s).map .lyap
  | .marked r => do
      let (.ktri,x) ← AbstractNouns.license B053.action (AbstractNouns.citation r) | none
      return .ktri (← AbstractNouns.ktriCore x)

def later (q : Query) : List B089.Step :=
  if q.reading = .result then (means q.base).toList.flatMap (B089.resultOf q.source)
  else []

inductive Plan where
  | ordinary (a : B088.Affix)
  | special (step : B089.Step)
  deriving Repr, DecidableEq

def plans (q : Query) : List Plan :=
  (earlier q).map .ordinary ++ (later q).map .special

-- coverage: 4.4.19 | requires_means | The inherited instrumental requirement for the result group excludes an accusative source.
-- coverage: 4.4.21 | requires_means | Exactly the bare lyap route can avoid the instrumental, and then only under the result heading.
-- connects: Panini.Batch.B088 | Panini.Batch.B089 | requires_means | The same case input checks the inherited instrumental and the exceptional indeclinable.
theorem requires_means (q : Query) (p : Plan) (hp : p ∈ plans q) :
    q.source = .instr ∨ (q.source = .bare ∧ q.reading = .result ∧
      means q.base = some (.lyap "apamitya") ∧ p = .special (.keep .kak)) := by
  by_cases hc : q.source = .instr
  · exact .inl hc
  right
  have h : earlier q = [] := by
    cases hb : q.base <;> simp [earlier, hb, hc, B088.select]
  simp only [plans, h, List.map_nil, List.nil_append, List.mem_map] at hp
  obtain ⟨s,hs,rfl⟩ := hp
  unfold later at hs
  split at hs
  · rename_i hr
    obtain ⟨m,hm,hs⟩ := List.mem_flatMap.mp hs
    cases m <;> simp [B089.resultOf, hc] at hs
    obtain ⟨⟨hb,rfl⟩,rfl⟩ := hs
    exact ⟨hb,hr,Option.mem_toList.mp hm,rfl⟩
  · contradiction


def marker : B088.Affix → B170.Marker
  | .Wak => .kit
  | .aR => .nit
  | _ => .plain

/-- On the listed nominal bases the only consonant ending is us.
Its explicit segmentation matters before any conversion to ṣ. -/
def exponent (s : String) : B088.Affix → Option (List Char)
  | .Ca => some (B159.expandInitial ['C','a'])
  | .aR => some ['a']
  | .Wak | .Wan | .zWan =>
    some (if s = "Danus" then B173.thaSuffix "Dan" "us" ['W','a']
          else B173.thaSuffix s "" ['W','a'])
  | _ => none

def ordinaryStem (s : String) (a : B088.Affix) : Option String := do
  let right ← exponent s a
  let left := B170.strengthen (.taddhita (marker a) false) s.data
  if s = "Danus" then
    let before ← Phonemes.slpToIAST? (String.mk left.dropLast)
    let after ← Phonemes.slpToIAST? (String.mk right)
    (B193.forms (B193.suffixSite before after)).head?
  else
    Phonemes.slpToIAST? (String.mk (B158.aiEdit (.tad .other) left ++ right))

-- coverage: 7.3.51 | bow | The distinct us ending of dhanus licenses k alone, unlike an unsegmented final s.
-- coverage: 8.3.39 | bow | In the resulting suffix junction the u before the visarga gives ṣ before ka.
-- connects: Panini.Batch.B173 | Panini.Batch.B193 | bow | The k replacement of ṭh provides a stop site for retroflexion.
-- connects: Panini.Batch.B088 | Panini.Batch.B170 | bow | The livelihood ṭhak triggers vṛddhi also in the consonant-final example left open by regularStem.
theorem bow :
    earlier (noun .living "Danus") = [.Wak] ∧
    B088.regularStem "Danus" .Wak = none ∧
    B173.thaSuffix "Danus" "" ['W','a'] = "ika".data ∧
    exponent "Danus" .Wak = some "ka".data ∧
    B193.readings (B193.suffixSite "dhānu" "ka") = [.retroflex] ∧
    ordinaryStem "Danus" .Wak = some "dhānuṣka" := by decide +kernel

def raw : B089.Means → String
  | .ktri s => s ++ "tri"
  | .nominal s | .lyap s => s

def spell (b : Base) : Plan → Option String
  | .ordinary a => match b with
    | .noun s => ordinaryStem s a
    | _ => none
  | .special step => (means b).bind fun m => B089.render (raw m) step

structure Trace where
  query : Query
  plan : Plan
  stem : String
  deriving Repr, DecidableEq

def derive (q : Query) : List Trace :=
  (plans q).flatMap fun p => (spell q.base p).toList.map (Trace.mk q p)

theorem derive_iff (q : Query) (r : Trace) :
    r ∈ derive q ↔ r.query = q ∧ r.plan ∈ plans q ∧ spell q.base r.plan = some r.stem := by
  cases r
  simp only [derive, List.mem_flatMap, List.mem_map, Option.mem_toList, Trace.mk.injEq]
  constructor
  · rintro ⟨p,hp,s,hs,rfl,rfl,rfl⟩; exact ⟨rfl,hp,hs⟩
  · rintro ⟨rfl,hp,hs⟩; exact ⟨_,hp,_,hs,rfl,rfl,rfl⟩

def stems (q : Query) := (derive q).map Trace.stem

-- coverage: 4.4.20 | marked_stems | The selected ḍu roots enter map only in the instrumental result relation, while the three ṭu roots yield no result here.
-- connects: Panini.Derivation.AbstractNouns | Panini.Batch.B089 | marked_stems | The marker analysis and pre-tri edits lead to precisely the same stem through the combined 4.4 selector.
theorem marked_stems (r : Marked) (c : B089.Source) (m : Reading) :
    stems ⟨m,.marked r,c⟩ =
      if m = .result then AbstractNouns.initialForms B053.action (AbstractNouns.citation r) (some c)
      else [] := by
  cases m with
  | result => cases r <;> cases c <;> decide +kernel
  | _ => rfl

/-- An ordinary noun cannot acquire a ktri analysis from its final letters. -/
theorem only_marked (q : Query) (h : Plan.special (.keep .map) ∈ plans q) :
    q.reading = .result ∧ q.source = .instr ∧
    (q.base = .marked .pac ∨ q.base = .marked .vap ∨ q.base = .marked .kr) := by
  have hq := requires_means q _ h
  have hc := hq.resolve_right (by simp)
  rcases q with ⟨m,b,c⟩
  change c = _ at hc
  subst c
  have hs : B089.Step.keep .map ∈ later ⟨m,b,.instr⟩ := by simpa [plans] using h
  simp [later] at hs
  obtain ⟨rfl,x,hx,hstep⟩ := hs
  cases x <;> simp [B089.resultOf] at hstep
  cases b with
  | noun s | lyap s => simp [means] at hx
  | marked r =>
    cases r <;> simp
    all_goals change none = some _ at hx; contradiction


/-! ## Checked stem inventory

The right-hand sides below are independent stem predictions, in
B088 order when a single expression has two suffix choices. -/

abbrev Row := Query × List String

def earning : List Row :=
  [(noun .living "vetana",["vaitanika"]),
   (noun .living "DanurdaRqa",["dhānurdaṇḍika"]),
   (noun .living "Danus",["dhānuṣka"]),
   (noun .living "daRqa",["dāṇḍika"]),
   (noun .living "jAla",["jālika"]),
   (noun .living "vasna",["vasnika"]),
   (noun .living "krayavikraya",["krayavikrayika"]),
   (noun .living "kraya",["krayika"]),
   (noun .living "vikraya",["vikrayika"]),
   (noun .living "AyuDa",["āyudhīya","āyudhika"])]

def carrying : List Row :=
  [(noun .carrying "utsaNga",["autsaṅgika"]),
   (noun .carrying "uqupa",["auḍupika"]),
   (noun .carrying "BastrA",["bhastrika"]),
   (noun .carrying "Barawa",["bharaṭika"]),
   (noun .carrying "vivaDa",["vivadhika","vaivadhika"]),
   (noun .carrying "vIvaDa",["vīvadhika","vaivadhika"]),
   (noun .carrying "kuwilikA",["kauṭilika"])]

def results : List Row :=
  [(noun .result "akzadyUta",["ākṣadyūtika"]),
   (noun .result "jAnuprahfta",["jānuprahṛtika"]),
   (⟨.result,.marked .pac,.instr⟩,["paktrima"]),
   (⟨.result,.marked .vap,.instr⟩,["uptrima"]),
   (⟨.result,.marked .kr,.instr⟩,["kṛtrima"]),
   (⟨.result,.lyap "apamitya",.bare⟩,["āpamityaka"]),
   (noun .result "yAcita",["yācitaka"])]

def contrasts : List Row :=
  [(noun .carati "jAla",["jālika"]), (noun .crossing "uqupa",["auḍupika"])]

def examples := earning ++ carrying ++ results ++ contrasts
def inventory := examples.map Prod.fst

-- coverage: 4.4.12 | checked | Pay, the bow and staff together or separately, and the net give the five expected livelihood stems.
-- coverage: 4.4.13 | checked | The four instances of ṭhan for trading keep their grade even in the individual purchase and sale terms.
-- coverage: 4.4.14 | checked | Āyudha yields both the cha form in īya and the ṭhan form in ika.
-- coverage: 4.4.15 | checked | Utsaṅga and uḍupa both undergo initial strengthening in the carrying reading.
-- coverage: 4.4.16 | checked | Bhastrā and bharaṭa give distinct ungraded carrying forms with ṣṭhan.
-- coverage: 4.4.17 | checked | The two initial quantities survive on one branch and converge under the renewed ṭhak.
-- coverage: 4.4.18 | checked | In the transport sense the two k sounds of kauṭilika belong to the base after aṇ attachment.
-- coverage: 4.4.19 | checked | The result heading restores ṭhak on akṣadyūta and jānuprahṛta.
-- coverage: 4.4.20 | checked | Pak, up and kṛ all feed tri plus compulsory ma, with no bare primary stem in the output.
-- coverage: 4.4.21 | checked | The indeclinable apamitya takes kak with vṛddhi and the instrumental yācita takes ungraded kan.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | checked | Cha expands to īya and the a of āyudha drops at its boundary.
-- connects: Panini.Batch.B170 | Panini.Batch.B173 | checked | Ṭhak and ṣṭhan both produce ika on the transport variants but only ṭhak merges the first vowels.
theorem checked : ∀ row ∈ examples, stems row.1 = row.2 := by
  unfold examples
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  repeat' first | apply And.intro | decide +kernel

/-- The two tests under nirvṛtta are compatible. There is no extra
default ṭhak on any of the compulsory or paired exceptions. -/
-- coverage: 4.4.19 | no_double_license | The ṭhak group never competes with the later map, kak or kan rules in this domain.
-- connects: Panini.Batch.B088 | Panini.Batch.B089 | no_double_license | On arbitrary inputs the combined selector can only use one of the two families.
theorem no_double_license (q : Query) : earlier q = [] ∨ later q = [] := by
  by_cases hr : q.reading = .result
  · rcases q with ⟨m,b,c⟩
    change m = .result at hr
    subst m
    cases b with
    | marked _ | lyap _ => exact Or.inl rfl
    | noun s =>
      by_cases hs : s ∈ lexical
      · right
        have h : ∀ x ∈ lexical, means (.noun x) ≠ some (.nominal "yācita") := by decide +kernel
        have hx := h s hs
        cases he : Phonemes.slpToIAST? s <;> simp [later, means, he, B089.resultOf] at hx ⊢
        all_goals simp [hx]
      · left; simp [earlier, shortList, hs]
  · right; simp [later, hr]

/-- Each selected suffix survives to a short-a stem that is usable in
the inflection engine, including the exceptional us case. -/
theorem inventory_total :
    ∀ q ∈ inventory, (derive q).map Trace.plan = plans q ∧ plans q ≠ [] ∧
      ∀ r ∈ derive q, (Retroflex.base? r.stem).isSome = true := by
  unfold inventory examples
  simp only [List.map_append, List.forall_mem_append]
  repeat' first | apply And.intro | decide +kernel


/-! ## Inflection and recovery

The target conventions are masculine for the person or agent, neuter
for a result. Use the ordinary seven cases of Paradigm with the two
pausal ablatives. Queries outside the sample can be passed explicitly
in the search domain. The inverse returns grammatical numbers, since
different counts can give the same plural. -/

def Trace.gender (r : Trace) : Paradigm.Gender :=
  if r.query.reading = .result then .neuter else .masc

def words (q : Query) (c : B063.Case) (k : Nat) : List String :=
  (derive q).flatMap fun r => (Paradigm.derive? r.stem r.gender c k).getD []

def recoverFrom (qs : List Query) (w : String) : List (Trace × Paradigm.Cell) :=
  (qs.flatMap derive).flatMap fun r => (Paradigm.analyze r.stem r.gender w).map (r,·)

def recover := recoverFrom inventory

theorem trace_iff (qs : List Query) (r : Trace) :
    r ∈ qs.flatMap derive ↔ r.query ∈ qs ∧ r ∈ derive r.query := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨q,hq,hr⟩
    rw [(derive_iff _ _).mp hr |>.1]
    exact ⟨hq,hr⟩
  · rintro ⟨h,hr⟩; exact ⟨_,h,hr⟩

theorem recover_iff (qs : List Query) (w : String) (r : Trace) (cn : Paradigm.Cell) :
    (r,cn) ∈ recoverFrom qs w ↔
      r.query ∈ qs ∧ r.plan ∈ plans r.query ∧ spell r.query.base r.plan = some r.stem ∧
      cn ∈ Paradigm.analyze r.stem r.gender w := by
  unfold recoverFrom
  rw [List.mem_flatMap]
  simp only [trace_iff, derive_iff, true_and, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t,⟨ht,hp,hs⟩,z,hz,rfl,rfl⟩; exact ⟨ht,hp,hs,hz⟩
  · rintro ⟨ht,hp,hs,hz⟩; exact ⟨_,⟨ht,hp,hs⟩,_,hz,rfl,rfl⟩

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B089 | inverse | For the shared result and agent pipeline recovery checks every source relation with the generated target case and number.
theorem inverse (qs : List Query) (q : Query) (w : String) (c : B063.Case) (k : Nat) :
    q ∈ qs ∧ w ∈ words q c k ↔
      ∃ r n, r.query = q ∧ NumberCase.number? k = some n ∧ (r,c,n) ∈ recoverFrom qs w := by
  constructor
  · rintro ⟨hq,hw⟩
    obtain ⟨r,hr,hword⟩ := List.mem_flatMap.mp hw
    obtain ⟨rfl,hp,hs⟩ := (derive_iff q r).mp hr
    have hex : ∃ ws, Paradigm.derive? r.stem r.gender c k = some ws ∧ w ∈ ws := by
      cases he : Paradigm.derive? r.stem r.gender c k with
      | none => rw [he] at hword; exact False.elim (List.not_mem_nil hword)
      | some ws => rw [he] at hword; exact ⟨ws,rfl,hword⟩
    obtain ⟨n,hn,ha⟩ := (Paradigm.derive_inverse_iff ..).mp hex
    exact ⟨r,n,rfl,hn,(recover_iff ..).mpr ⟨hq,hp,hs,ha⟩⟩
  · rintro ⟨r,n,rfl,hn,hr⟩
    obtain ⟨hq,hp,hs,ha⟩ := (recover_iff ..).mp hr
    obtain ⟨ws,he,hw⟩ := (Paradigm.derive_inverse_iff r.stem w r.gender c k).mpr ⟨n,hn,ha⟩
    exact ⟨hq,List.mem_flatMap.mpr ⟨r,(derive_iff ..).mpr ⟨rfl,hp,hs⟩,by simpa [he]⟩⟩

theorem outputs :
    words (noun .living "Danus") .nom 1 = ["dhānuṣkaḥ"] ∧
    words (noun .living "AyuDa") .nom 1 = ["āyudhīyaḥ","āyudhikaḥ"] ∧
    words (noun .carrying "kuwilikA") .nom 1 = ["kauṭilikaḥ"] ∧
    words (noun .result "akzadyUta") .nom 1 = ["ākṣadyūtikam"] ∧
    words ⟨.result,.marked .kr,.instr⟩ .nom 1 = ["kṛtrimam"] ∧
    words ⟨.result,.lyap "apamitya",.bare⟩ .acc 1 = ["āpamityakam"] ∧
    words (noun .result "yAcita") .acc 1 = ["yācitakam"] := by decide +kernel


-- coverage: 4.4.17 | four_readings | Two source quantities and two direct dual case readings coincide in vaivadhikau. Both trace back to ṭhak.
theorem four_readings :
    let a : Trace := ⟨noun .carrying "vivaDa",.ordinary .Wak,"vaivadhika"⟩
    let b : Trace := ⟨noun .carrying "vIvaDa",.ordinary .Wak,"vaivadhika"⟩
    recover "vaivadhikau" =
      [(a,.nom,.du),(a,.acc,.du),(b,.nom,.du),(b,.acc,.du)] := by
  decide +kernel

theorem controls :
    plans (noun .carrying "jAla") = [] ∧
    plans (noun .living "BastrA") = [] ∧
    plans (noun .result "tri") = [] ∧
    plans (noun .result "kftri") = [] ∧
    plans (noun .result "apamitya") = [] ∧
    plans ⟨.result,.lyap "apamitya",.instr⟩ = [] ∧
    plans ⟨.result,.noun "yAcita",.bare⟩ = [] ∧
    plans ⟨.result,.marked .kr,.acc⟩ = [] ∧
    words (noun .result "akzadyUta") .nom 0 = [] := by decide +kernel


/-! ## Which distinctions survive in feminine stems?

For the ordinary agent uses take independent short-a derivatives with
no competing lexical rule. Keep the feminine suffix identity in the
answer. The ṣ of ṣṭhan is a marker. Plain ṭhan in 4.4.13 lacks it.
The feminine output here is a stem only.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.16.htm
-/

def feminineBase (b : String) (a : B088.Affix) : List B065.Form :=
  if a = .zWan then B065.markedOrGaura b (some 'ṣ')
  else
    let name := match a with
      | .Wak => "ṭhak" | .Wan => "ṭhan" | .Ca => "cha" | .aR => "aṇ" | _ => ""
    if name = "" then []
    else if B064.fromSuffix name false = .ngip then [B065.nip b] else [B065.tap b]

def feminine (q : Query) : List B065.Form :=
  if q.reading = .result then []
  else (derive q).flatMap fun r =>
    match r.plan with
    | .ordinary a => (Retroflex.base? r.stem).toList.flatMap (feminineBase · a)
    | _ => []

-- coverage: 4.1.15 | marked_contrast | Ṭhak and aṇ take ṅīp on the regular agent derivatives. Plain ṭhan still has ṭāp.
-- coverage: 4.1.41 | marked_contrast | The ṣ of ṣṭhan requires ṅīṣ even when ṭhan would yield ṭāp.
-- connects: Panini.Batch.B064 | Panini.Batch.B065 | marked_contrast | Ordinary named and ṣ-marked suffixes are distinguished before both project to long ī.
theorem marked_contrast (b : String) :
    feminineBase b .Wak = [B065.nip b] ∧ feminineBase b .aR = [B065.nip b] ∧
    feminineBase b .Wan = [B065.tap b] ∧ feminineBase b .zWan = [B065.nis b] := by
  exact ⟨rfl,rfl,rfl,(B065.marker_and_list b none).1⟩

-- coverage: 4.4.13 | feminine_agents | Even the combined buying and selling expression gives a feminine in ā after unmarked ṭhan.
-- coverage: 4.4.16 | feminine_agents | The ṣ marker survives as a condition on the feminine derivatives of bhastrā and bharaṭa.
-- coverage: 4.4.17 | feminine_agents | Both carrying alternatives end in ī in the feminine, with distinct affix histories.
-- connects: Panini.Batch.B088 | Panini.Batch.B065 | feminine_agents | Trading and carrying feed different feminine routes from the masculine ending ika.
theorem feminine_agents :
    B065.stems (feminine (noun .living "krayavikraya")) = ["krayavikrayikā"] ∧
    B065.stems (feminine (noun .carrying "BastrA")) = ["bhastrikī"] ∧
    B065.stems (feminine (noun .carrying "Barawa")) = ["bharaṭikī"] ∧
    feminine (noun .carrying "vivaDa") = [B065.nis "vivadhik", B065.nip "vaivadhik"] ∧
    feminine (noun .carrying "vIvaDa") = [B065.nis "vīvadhik", B065.nip "vaivadhik"] := by
  decide +kernel

-- coverage: 4.4.10 | shared_net | The parpādi use of jāla gives ṣṭhan, despite having the same masculine and feminine spellings as the livelihood form.
-- coverage: 4.4.12 | shared_net | Livelihood ṭhak and its ṅīp derivative survive as distinct analyses of the two homophones.
theorem shared_net :
    recover "jālikaḥ" =
      [(⟨noun .living "jAla",.ordinary .Wak,"jālika"⟩,.nom,.sg),
       (⟨noun .carati "jAla",.ordinary .zWan,"jālika"⟩,.nom,.sg)] ∧
    feminine (noun .living "jAla") = [B065.nip "jālik"] ∧
    feminine (noun .carati "jAla") = [B065.nis "jālik"] ∧
    B065.stems (feminine (noun .living "jAla")) =
      B065.stems (feminine (noun .carati "jAla")) := by decide +kernel

theorem shared_raft :
    recover "auḍupikaḥ" =
      [(⟨noun .carrying "uqupa",.ordinary .Wak,"auḍupika"⟩,.nom,.sg),
       (⟨noun .crossing "uqupa",.ordinary .Wak,"auḍupika"⟩,.nom,.sg)] := by decide +kernel

end Panini.Derivation.LivelihoodForms
