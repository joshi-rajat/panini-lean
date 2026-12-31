import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.ActiveChoice
import Panini.Derivation.Denominative
import Panini.Derivation.VerbalStem
import Panini.Derivation.Markers

/-!
# Acquiring a colour and choosing the present ending

The Kāśikā prints nīla, harita and pīta beside lohita. Follow the
Nyāsa's correction at 3.1.13. Those three belong with the preceding
group. The test of the printed list below deliberately offers all four
names to the lohitādi test, so that the transfer actually excludes
kyaṣ. An available kyaṅ retains ṅ for voice despite the shared audible
ya. For kyaṣ we follow the Kāśikā on 1.3.90, optional middle with
residual active. It gives lohitāyati and lohitāyate, also fixing our
reading of the inconsistent vowel length in the 3.1.13 transcription.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.90.htm

The earlier Denominative.change_exact used four other bhṛśādi samples.
Denominative.two_series treated lohita and ḍāc in third singular.
Here bearer-indexed observations supply the transition and the bearer
also controls ordinary agreement. The shared short-a realization from
Denominative.y_stems feeds the full present grid. In particular only a
surviving middle dual in the first two triplets supplies the ā that
becomes iy and then loses y before the dental. The new examples are
predictions under that analysis.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.66.htm

Scope is one analysed unprefixed nominal in its short-a shape after
internal suP loss, synthetic kartari laṭ with ordinary śap. The snapshots
are complete for the queried property and bearers. Each party identifier
names one individual or group. A separate record identifies predications
of becoming and prior cvi analyses on this occasion. No inference from
spelling, other senses of the names, analytic paraphrases, ḍāc, further
open-group members, competing voice grounds, accent, final s changes or
external junction. An empty output excludes only these synthetic words.
-/

namespace Panini.Whole.AgentWish

open Batch Grammar Certified Derivation
open B018 (Pada)
open B008 (Phone oral)
open RootFormation (Step)

inductive Hue where
  | lohita | nila | harita | pita
  deriving DecidableEq

def Hue.front : Hue → String
  | .lohita => "lohit" | .nila => "nīl" | .harita => "harit" | .pita => "pīt"

def Hue.code : Hue → Nat
  | .lohita => 0 | .nila => 1 | .harita => 2 | .pita => 3

abbrev Facts := List (Nat × Hue)

structure Input where
  hue : Hue
  party : Personal.Party
  prior : Facts
  later : Facts
  becoming : List Nat
  cvi : Facts := []
  associate : Option B018.Associate := none

def Acquired (x : Input) :=
  x.party.id ∈ x.becoming ∧ (x.party.id,x.hue) ∉ x.cvi ∧
  (x.party.id,x.hue) ∉ x.prior ∧ (x.party.id,x.hue) ∈ x.later

def Domain (x : Input) := Acquired x ∧ x.party.count ≠ 0

def atParty (i : Nat) (xs : Facts) :=
  xs.filterMap fun (j,c) => if i = j then some c.code else none

theorem observation (i : Nat) (c : Hue) (xs : Facts) :
    c.code ∈ atParty i xs ↔ (i,c) ∈ xs := by
  have unique (a b : Hue) : a.code = b.code ↔ a = b := by
    cases a <;> cases b <;> decide
  simp [atParty,List.mem_filterMap,Prod.exists,Option.ite_none_right_eq_some,unique]

def scene (x : Input) : RootFormation.Change :=
  { citation := x.hue.front ++ "a", initial := x.hue.front.toList, last := .vowel 'a',
    prior := atParty x.party.id x.prior, later := atParty x.party.id x.later,
    property := x.hue.code, becoming := x.becoming.contains x.party.id,
    cvi := x.cvi.contains (x.party.id,x.hue), family := .openLohita }

theorem transition (x : Input) : RootFormation.NewProperty (scene x) ↔ Acquired x := by
  simp [RootFormation.NewProperty,scene,observation,Acquired,Bool.eq_false_iff]

inductive Kya where
  | kyan | kyas
  deriving DecidableEq

def Kya.tag : Kya → RootFormation.Affix
  | .kyan => .kyan | .kyas => .kyas

def affixed (h : Hue) (k : Kya) : Step := .add (h.front ++ "a") k.tag

def red (x : Input) :=
  RootFormation.run RootFormation.changeKyas ⟨scene x,affixed x.hue .kyas⟩

def ordinary (x : Input) :=
  RootFormation.run RootFormation.changeKyan ⟨scene x,affixed x.hue .kyan⟩

open RootFormation in
theorem red_iff (x : Input) : red x = true ↔ Acquired x ∧ x.hue = .lohita := by
  have entry : ((scene x).dac ∨ (scene x).citation = "lohita" ∨
      ((scene x).family = .openLohita ∧ (scene x).citation ∉ transferred)) ↔
      x.hue = .lohita := by
    unfold scene
    dsimp only
    cases x.hue <;> decide
  have alt : OptionOf (scene x).stem .kyas (affixed x.hue .kyas) := .inl rfl
  rw [red,exactRed.iff_spec]
  change (NewProperty (scene x) ∧ _ ∧ OptionOf _ _ _) ↔ _
  rw [transition,entry,and_iff_left alt]

open RootFormation in
theorem ordinary_iff (x : Input) :
    ordinary x = true ↔ Acquired x ∧ x.hue ≠ .lohita := by
  have entry : ((scene x).citation ∈ original ∨ (scene x).citation ∈ transferred) ↔
      x.hue ≠ .lohita := by
    change (x.hue.front ++ "a" ∈ original ∨ x.hue.front ++ "a" ∈ transferred) ↔ _
    cases x.hue <;> decide
  have alt : affixed x.hue .kyan = .analytic ∨
      ∃ w, ChangeResult (scene x) w ∧ affixed x.hue .kyan = .add w .kyan :=
    .inr ⟨_,(cutFinal_iff _ _).mpr rfl,rfl⟩
  rw [ordinary,exactNew.iff_spec]
  change (NewProperty (scene x) ∧ _ ∧ _) ↔ _
  rw [transition,entry,and_iff_left alt]

def choose (x : Input) : Option Kya :=
  if red x then some .kyas else if ordinary x then some .kyan else none

def required (c : Hue) : Kya := if c = .lohita then .kyas else .kyan

theorem choose_iff (x : Input) (k : Kya) :
    choose x = some k ↔ Acquired x ∧ k = required x.hue := by
  by_cases u : Acquired x <;> by_cases r : x.hue = .lohita <;>
    simp [choose,red_iff,ordinary_iff,required,u,r,eq_comm (b := k)]

/-- This exclusion is independent of which of the two tests is tried first. -/
theorem correction (x : Input) (h : Acquired x) (t : x.hue ≠ .lohita) :
    (scene x).family = .openLohita ∧ red x = false ∧ ordinary x = true := by
  exact ⟨rfl,Bool.eq_false_iff.mpr (fun g => t ((red_iff x).mp g).2),
    (ordinary_iff x).mpr ⟨h,t⟩⟩

structure Site where
  front : String
  kind : Kya
  slot : Personal.Agreement

def prepare (x : Input) : List (Step × Site) :=
  (choose x).toList.flatMap fun k =>
    (Personal.controller x.party x.associate).toList.map fun a =>
      (affixed x.hue k,⟨x.hue.front,k,a⟩)

def Fits (x : Input) (a : Personal.Agreement) :=
  a.person = B018.agree x.party.id x.associate ∧ Personal.CountFits x.party.count a.number

theorem fits_iff (x : Input) (a : Personal.Agreement) :
    Personal.controller x.party x.associate = some a ↔ Fits x a :=
  Personal.controller_iff x.party x.associate a.person a.number

def Prepared (x : Input) (t : Step) (s : Site) :=
  Acquired x ∧ ∃ a, Fits x a ∧ t = affixed x.hue (required x.hue) ∧
    s = ⟨x.hue.front,required x.hue,a⟩

theorem prepared_iff (x : Input) (t : Step) (s : Site) :
    (t,s) ∈ prepare x ↔ Prepared x t s := by
  simp only [prepare,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
    Prod.mk.injEq,choose_iff,fits_iff,Prepared]
  constructor
  · rintro ⟨k,⟨h,rfl⟩,a,f,rfl,rfl⟩
    exact ⟨h,a,f,rfl,rfl⟩
  · rintro ⟨h,a,f,rfl,rfl⟩
    exact ⟨_,⟨h,rfl⟩,a,f,rfl,rfl⟩

def first : Pass Input Step Site where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepared_iff
  progress x := by
    constructor
    · rintro ⟨h,n⟩
      cases c : Personal.controller x.party x.associate with
      | none => exact (n ((Personal.controller_missing ..).mp c)).elim
      | some a => exact ⟨_,_,h,a,(fits_iff ..).mp c,rfl,rfl⟩
    · rintro ⟨_,_,h,a,f,_⟩
      have c := (fits_iff x a).mpr f
      exact ⟨h,fun n => by rw [(Personal.controller_missing ..).mpr n] at c; contradiction⟩

def finalMarker : Kya → B008.Consonant
  | .kyan => .stop .velar .nasal | .kyas => .ss

def taught (k : Kya) : List Phone :=
  [.c (.stop .velar .voiceless),.c .y,oral .a,.c (finalMarker k)]

def log (k : Kya) := Markers.parse (.affix false false) (taught k)

theorem erased (k : Kya) :
    Markers.source (log k) = taught k ∧
    Markers.spell (Markers.audible (log k)) = "ya" ∧
    Markers.deleted (log k) = [.c (.stop .velar .voiceless),.c (finalMarker k)] :=
  ⟨(Markers.accounting _ _).1,by cases k <;> rfl,by cases k <;> rfl⟩

def inherent (k : Kya) : ItMarkers.RootSelection :=
  ⟨(log k).map Markers.Event.piece,⟨.series,.atmanepada⟩⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.ItMarkers | inherent_iff | The two affix logs retain different deleted consonants on the derived root. Only one supplies an obligatory middle ground.
theorem inherent_iff (k : Kya) :
    ItMarkers.inherent (inherent k) = true ↔ k = .kyan := by
  have pieces : (inherent k).markers =
      [.marker (.c (.stop .velar .voiceless)),.kept (.c .y),.kept (oral .a),
       .marker (.c (finalMarker k))] := by cases k <;> rfl
  have ask : ItMarkers.middle (inherent k).ask := .inl ⟨rfl,rfl⟩
  rw [ItMarkers.exactInherent.iff_spec,ItMarkers.inherentSpec,pieces,and_iff_left ask]
  cases k <;> simp [finalMarker]

def optional (s : Site) (p : Pada) : ActiveChoice.Query :=
  {stem := if (Markers.deleted (log s.kind)).contains (.c .ss) then .kyas else .other,
   candidate := .ting (Agreement.make p s.slot.person s.slot.number).index}

-- connects: Panini.Whole.Agreement | Panini.Certified.ActiveChoice | optional_iff | The kyaṣ alternative applies to the actual personal candidate in either series, identified after marker loss.
theorem optional_iff (s : Site) (p : Pada) :
    ActiveChoice.both ActiveChoice.nominal (optional s p) = true ↔ s.kind = .kyas := by
  let i := (Agreement.make p s.slot.person s.slot.number).index
  have finite : ActiveChoice.Active (optional s p) ∨ ActiveChoice.Middle (optional s p) := by
    by_cases h : i.val < 9
    · exact .inl ⟨rfl,.inl ⟨i,rfl,h⟩⟩
    · exact .inr ⟨rfl,.inl ⟨i,rfl,Nat.le_of_not_lt h⟩⟩
  rw [ActiveChoice.exactNominal.iff_spec,ActiveChoice.NominalOption,and_iff_left finite]
  change (if (Markers.deleted (log s.kind)).contains (.c .ss) then
    ActiveChoice.Stem.kyas else .other) = .kyas ↔ _
  rw [(erased s.kind).2.2]
  cases s.kind <;> decide

def voices (s : Site) :=
  [Pada.parasmai,.atmane].filter fun p =>
    if ItMarkers.inherent (inherent s.kind) then p == .atmane
    else ActiveChoice.both ActiveChoice.nominal (optional s p)

-- connects: Panini.Certified.ItMarkers | Panini.Certified.ActiveChoice | voices_iff | Obligatory middle takes priority. Only the ṅ-free derivative here supplies the independent option.
theorem voices_iff (s : Site) (p : Pada) :
    p ∈ voices s ↔ p = .atmane ∨ s.kind = .kyas := by
  have exhaustive : p ∈ [Pada.parasmai,.atmane] := by cases p <;> simp
  rw [voices,List.mem_filter,and_iff_right exhaustive]
  by_cases h : s.kind = .kyan
  · rw [if_pos ((inherent_iff _).mpr h)]
    simp [h]
  · have v : s.kind = .kyas := by cases e : s.kind <;> first | rfl | contradiction
    rw [if_neg (mt (inherent_iff _).mp h),optional_iff]
    simp [v]

def stem (s : Site) :=
  Denominative.stem (s.front ++ "a")
    (match s.kind with | .kyan => .kyan | .kyas => .kyas)

theorem common (s : Site) : stem s = [s.front ++ "āya"] := by
  unfold stem
  cases s.kind
  · exact (Denominative.y_stems s.front).2.1
  · exact (Denominative.y_stems s.front).2.2

def finish (s : Site) : List (Pada × String) :=
  (stem s).flatMap fun b =>
    (voices s).map fun p =>
      (p,String.mk b.toList.dropLast ++ VerbalStem.boundary (Personal.realize .lat s.slot p))

def Realized (s : Site) (p : Pada) (w : String) :=
  (p = .atmane ∨ s.kind = .kyas) ∧
    w = (s.front ++ "āy") ++ VerbalStem.expected .lat s.slot p

-- connects: Panini.Derivation.Denominative | Panini.Derivation.VerbalStem | finish_iff | Share the thematic vowel licensed by the earlier ya plus śap join with the actual tiṅ boundary in both series.
theorem finish_iff (s : Site) (p : Pada) (w : String) :
    (p,w) ∈ finish s ↔ Realized s p w := by
  have edge : String.mk (s.front ++ "āya").toList.dropLast = s.front ++ "āy" := by
    rw [show s.front ++ "āya" = (s.front ++ "āy") ++ "a" by rw [String.append_assoc]; rfl]
    simp
    rfl
  simp only [finish,common,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map,
    Prod.mk.injEq,edge,voices_iff,Realized]
  constructor
  · rintro ⟨q,h,rfl,rfl⟩
    exact ⟨h,by rw [(VerbalStem.boundary_grid ..).2.2]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨p,h,rfl,by rw [(VerbalStem.boundary_grid ..).2.2]⟩

def second : Pass Site Pada String where
  accepts _ := True
  allows := Realized
  run := finish
  checked := finish_iff
  progress _ := ⟨fun _ => ⟨.atmane,_,.inl rfl,rfl⟩,fun _ => trivial⟩

def grammar := first.chain second (fun _ _ _ _ => trivial)

def Reading (x : Input) (a : Personal.Agreement) (p : Pada) (w : String) :=
  Acquired x ∧
  Agreement.CertifiedChoice x.party x.associate p (Agreement.make p a.person a.number) ∧
  (p = .atmane ∨ x.hue = .lohita) ∧
  w = (x.hue.front ++ "āy") ++ VerbalStem.expected .lat a p

theorem reading_iff (x : Input) (a : Personal.Agreement) (p : Pada) (w : String) :
    Reading x a p w ↔ Acquired x ∧ Fits x a ∧
      Realized ⟨x.hue.front,required x.hue,a⟩ p w := by
  have ag : Agreement.CertifiedChoice x.party x.associate p
      (Agreement.make p a.person a.number) ↔ Fits x a := by
    rw [Agreement.controls,← fits_iff]
    exact and_iff_left rfl
  have colour : required x.hue = .kyas ↔ x.hue = .lohita := by
    cases x.hue <;> decide
  simp only [Reading,ag,Realized,colour]

-- connects: Panini.Certified.RootFormation | Panini.Certified.ActiveChoice | histories | Corrected gaṇa membership from the new state decides whether a second series can reach this controller.
-- connects: Panini.Certified.ItMarkers | Panini.Derivation.VerbalStem | histories | A deleted ṅ narrows the endings that can undergo later boundary edits on the common āya stem.
theorem histories (x : Input) (t : Step) (s : Site) (p : Pada) (w : String) :
    ((t,s,p),w) ∈ grammar.run x ↔
      ∃ a, Reading x a p w ∧ t = affixed x.hue (required x.hue) ∧
        s = ⟨x.hue.front,required x.hue,a⟩ := by
  rw [grammar.checked]
  change (Prepared x t s ∧ Realized s p w) ↔ _
  simp only [Prepared,reading_iff]
  constructor
  · rintro ⟨⟨h,a,f,rfl,rfl⟩,k⟩
    exact ⟨a,⟨h,f,k⟩,rfl,rfl⟩
  · rintro ⟨a,⟨h,f,k⟩,rfl,rfl⟩
    exact ⟨⟨h,a,f,rfl,rfl⟩,k⟩

-- connects: Panini.Certified.RootFormation | Panini.Whole.Agreement | sound_complete | The party bearing the new colour controls the independently certified person and number of every surviving surface reading.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ a p, Reading x a p w := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨t,s,p⟩,_⟩,h,rfl⟩
    obtain ⟨a,g,_⟩ := (histories ..).mp h
    exact ⟨a,p,g⟩
  · rintro ⟨a,p,h⟩
    exact ⟨_,(histories ..).mpr ⟨a,h,rfl,rfl⟩,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [Pass.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Input} {t : Step} {s : Site} (h : (t,s) ∈ prepare x) :
    ∃ p w, ((t,s,p),w) ∈ grammar.run x :=
  first.continues second (fun _ _ _ _ => trivial) h

/-- At the counted controller's slot an active spelling cannot be
recovered from a homophonous middle analysis. This test sees the
surface alone, with neither the assigned affix nor the trace. -/
-- connects: Panini.Whole.Agreement | Panini.Derivation.VerbalStem | active_iff | For one controller the thematic boundary keeps the active alternative distinguishable in every slot.
theorem active_iff (x : Input) (a : Personal.Agreement) (f : Fits x a) :
    (x.hue.front ++ "āy") ++ VerbalStem.expected .lat a .parasmai ∈ grammar.outputs x ↔
      Acquired x ∧ x.hue = .lohita := by
  rw [sound_complete]
  constructor
  · rintro ⟨b,p,r⟩
    obtain ⟨h,g,_⟩ := (reading_iff ..).mp r
    have eq : a = b := Option.some.inj
      (((fits_iff ..).mpr f).symm.trans ((fits_iff ..).mpr g))
    subst b
    refine ⟨h,?_⟩
    rcases r.2.2.1 with rfl|e
    · have same := congrArg String.data r.2.2.2
      simp only [String.data_append] at same
      have bad : VerbalStem.expected .lat a .parasmai = VerbalStem.expected .lat a .atmane :=
        congrArg String.mk (List.append_cancel_left same)
      have separate (j : Personal.Agreement) :
          VerbalStem.expected .lat j .parasmai ≠ VerbalStem.expected .lat j .atmane := by
        rcases j with ⟨who,n⟩
        cases who <;> cases n <;> decide
      exact (separate a bad).elim
    · exact e
  · rintro ⟨h,c⟩
    exact ⟨a,.parasmai,(reading_iff ..).mpr ⟨h,f,.inr (by simp [required,c]),rfl⟩⟩

def LostGlide (a : Personal.Agreement) (p : Pada) :=
  let e := Personal.realize .lat a p
  VerbalStem.glide (VerbalStem.substituted e) ≠ VerbalStem.substituted e

/-- For a non-uttama dual the middle must undergo the iy step and
lose its glide. A genuine acquired lohita is exactly when the same
input also permits a derivation avoiding that edit. -/
-- connects: Panini.Certified.RootFormation | Panini.Derivation.VerbalStem | dual_contrast | A transferred colour forces the dual iy edit and glide loss. For lohita a second derivation bypasses both.
theorem dual_contrast (x : Input) (a : Personal.Agreement)
    (h : Acquired x) (f : Fits x a) (d : a.number = .dvi) (u : a.person ≠ .uttama) :
    (∃ t s p w, ((t,s,p),w) ∈ grammar.run x ∧ s.slot = a ∧ ¬ LostGlide a p) ↔
      x.hue = .lohita := by
  have edit (p : Pada) : LostGlide a p ↔ p = .atmane := by
    have b := VerbalStem.boundary_edits .lat a p
    exact b.2.2.trans (b.2.1.trans (and_iff_left ⟨d,u⟩))
  constructor
  · rintro ⟨t,s,p,w,g,_,n⟩
    obtain ⟨_,r,_⟩ := (histories ..).mp g
    exact r.2.2.1.resolve_left (mt (edit p).mpr n)
  · intro redHue
    have r : Reading x a .parasmai
        ((x.hue.front ++ "āy") ++ VerbalStem.expected .lat a .parasmai) := by
      rw [reading_iff]
      exact ⟨h,f,.inr (by simp [required,redHue]),rfl⟩
    exact ⟨_,_,.parasmai,_,(histories ..).mpr ⟨a,r,rfl,rfl⟩,rfl,
      mt (edit .parasmai).mp (by decide)⟩

/-- Two fixed passes. The observation projections are structural scans
of finite lists. A single attachment feeds at most two personal joins. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  have last (s : Site) : (finish s).length ≤ 2 := by
    simp only [finish,common,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    exact List.length_filter_le _ _
  rw [grammar,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap (fun s => (finish s).map Prod.snd)).length ≤ 2
  cases c : choose x <;> cases a : Personal.controller x.party x.associate <;>
    simp [prepare,c,a,last]

def sample (h : Hue) (n : Nat) : Input :=
  {hue := h, party := ⟨7,n⟩, prior := [(3,h)], later := [(7,h)], becoming := [7]}

theorem cited :
    grammar.outputs (sample .lohita 1) = ["lohitāyati","lohitāyate"] := by decide

theorem predictions :
    grammar.outputs (sample .nila 2) = ["nīlāyete"] ∧
    grammar.outputs (sample .lohita 2) = ["lohitāyatas","lohitāyete"] ∧
    grammar.outputs (sample .harita 3) = ["haritāyante"] ∧
    grammar.outputs {sample .pita 2 with associate := some ⟨.yusmad,7,.spoken⟩} =
      ["pītāyethe"] ∧
    grammar.outputs {sample .pita 2 with associate := some ⟨.yusmad,3,.spoken⟩} =
      ["pītāyete"] := by decide

theorem controls :
    "nīlāyati" ∉ grammar.outputs (sample .nila 1) ∧
    grammar.outputs {sample .nila 1 with prior := [(7,.nila)]} = [] ∧
    grammar.outputs {sample .nila 1 with later := [(3,.nila),(7,.pita)]} = [] ∧
    grammar.outputs {sample .lohita 2 with cvi := [(7,.lohita)]} = [] ∧
    grammar.outputs {sample .harita 2 with becoming := [3]} = [] ∧
    grammar.outputs (sample .pita 0) = [] := by decide

end Panini.Whole.AgentWish
