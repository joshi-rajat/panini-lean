import Panini.Whole.CommandVerb
import Panini.Whole.CopyStem
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.PastStems
import Panini.Certified.ItMarkers
import Panini.Batch.B175

/-!
# Which dā or dhā reaches hi?

Ordinary, unprefixed, agent loṭ in the singular address branch of
`Directive`. Choose the parasmaipada reading where available, outside
self-benefit and other special voice contexts. We screen the inherent
middle marker of deṅ. We exclude tātaṅ, Vedic alternatives and accent.
Lexical identity, gaṇa, and the analysis of the directive are inputs to
the grammar. Only the eight specific entries of `Labels.Root` are studied.

The scope is **direct root contact** with hi. Every entry is screened
for the intervening class sign. We stop on a surviving sign and make no
prediction of its later stem or ending. Ślu calls the actual copy pass.
Luk exposes the same boundary without making a copy. Thus even among
exposed ā stems the lexical designation matters. The first occurrence
in the trace is after shortening, before any later deaspiration. It is
removed whole in the two successful ghu cases.

* Kāśikā on the two exclusions and Nyāsa on the six ghu roots, in
  particular the four reasons why the hi prescription cannot apply
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.20.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.119.htm
* Dhātuvṛtti entries collected at the daip headword, including adādi
  dāp. Compare the ordinary loṭ forms dāhi and dehi in the dā paradigm
  https://kosha.sanskrit.today/word/sa/दैप्
  https://www.verbix.com/sanskrit/verb/दा
* Kāśikā on the different losses of śap and the apit replacement
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.75.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
* The general ā loss, the ī exception excluding ghu, and the actual dehi
  sequence in which 6.4.119 wins over ordinary abhyasta treatment
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/prakriyAH/tiNantAni/DudA_~n_juhotyAdi/
-/

namespace Panini.Whole.GhuScope

open Batch Certified
open Labels (Root)
open Directive (Speech Eligible hi following)
open StemElisions (Text)

structure Input where
  entry : Root
  speech : Speech

def key : Root → String
  | .«ḍudāñ» => "ḍudāñ"
  | .«ḍudhāñ» => "ḍudhāñ"
  | .«dāṇ» => "dāṇ"
  | .«dheṭ» => "dheṭ"
  | .«do» => "do"
  | .«deṅ» => "deṅ"
  | .«dāp» => "dāp"
  | .daip => "daip"
  | .other => ""

def gana : Root → PastStems.Class
  | .«ḍudāñ» | .«ḍudhāñ» => .hu
  | .«do» => .div
  | .«dāp» => .ad
  | .other => .other ""
  | _ => .bhu

/-- Projection to the only relevant inherent middle signal in this lexicon. -/
def voice (r : Root) : ItMarkers.RootSelection :=
  ⟨if r == .«deṅ» then [.marker (.c (.stop .velar .nasal))] else [],
    .series,.atmanepada⟩

theorem middle_iff (r : Root) : ItMarkers.inherent (voice r) = true ↔ r = .«deṅ» := by
  rw [ItMarkers.exactInherent.iff_spec]
  by_cases h : r = .«deṅ» <;> simp [ItMarkers.inherentSpec,ItMarkers.middle,voice,h]

def seed (r : Root) (x : B062.Imperative) : PastStems.Input :=
  {root := .lex (key r), gana := gana r, current := none, next := .hi,
   sarva := Absolutives.assigns (Directive.designation x) .sarvadhatuka}

def trial (r : Root) (x : B062.Imperative) (a : PastStems.Marker) : PastStems.Query :=
  ⟨seed r x,PastStems.execute (seed r x) (.put a)⟩

def erasure (r : Root) (x : B062.Imperative) (k : RootChanges.Operation) : RootChanges.Theme :=
  ⟨match gana r with
    | .ad => .adadi
    | .hu => .juhotyadi
    | _ => .other, (if (trial r x .sap).out.slot == .sap then .sap else .other), k⟩

inductive Route where
  | outside | middle | syan | sap | luk | slu
  deriving DecidableEq, Repr

def route (r : Root) (x : B062.Imperative) : Route :=
  if r == .other then .outside
  else if ItMarkers.inherent (voice r) then .middle
  else if PastStems.run (PastStems.forClass .div .syan) (trial r x .syan) then .syan
  else if PastStems.run PastStems.sap (trial r x .sap) then
    if RootChanges.sapBy .slu (erasure r x .slu) then .slu
    else if RootChanges.sapBy .luk (erasure r x .luk) then .luk
    else .sap
  else .outside

theorem agent (r : Root) (x : B062.Imperative) : PastStems.Stem (seed r x) :=
  ⟨⟨Directive.designated _,rfl⟩,.inl rfl⟩

theorem gives (r : Root) (x : B062.Imperative) (m : PastStems.Marker) :
    PastStems.Gives (trial r x m) m :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | route_eq | Resolve śyan first, then distinguish the two kinds of śap loss and a live intervening śap at this same ending.
theorem route_eq (r : Root) (x : B062.Imperative) :
    route r x = match r with
      | .«ḍudāñ» | .«ḍudhāñ» => .slu
      | .«dāp» => .luk
      | .«do» => .syan
      | .«deṅ» => .middle
      | .other => .outside
      | _ => .sap := by
  have div : PastStems.run (PastStems.forClass .div .syan) (trial r x .syan) = true ↔
      gana r = .div := by
    rw [PastStems.exactDivadi.iff_spec,PastStems.Divadi]
    exact ⟨fun h => h.2.1,fun h => ⟨agent r x,h,gives r x .syan⟩⟩
  have sap : PastStems.run PastStems.sap (trial r x .sap) = true :=
    (PastStems.exactSap.iff_spec _).mpr ⟨agent r x,gives r x .sap⟩
  have slu : RootChanges.sapBy .slu (erasure r x .slu) = true ↔ gana r = .hu := by
    rw [RootChanges.exactHu.iff_spec]
    cases r <;> simp [RootChanges.huSpec,erasure,gana,trial,PastStems.execute,PastStems.shape]
  have luk : RootChanges.sapBy .luk (erasure r x .luk) = true ↔ gana r = .ad := by
    rw [RootChanges.exactAd.iff_spec]
    cases r <;> simp [RootChanges.adSpec,erasure,gana,trial,PastStems.execute,PastStems.shape]
  simp only [route,middle_iff,div,sap,if_true,slu,luk,beq_iff_eq]
  cases r <;> simp [gana]

/-! Only the two juhotyādi inputs and adādi dāp call the following
translator. Their lexical forms are dā and dhā. -/

def host (r : Root) : B123.Host :=
  .one ⟨[if Labels.family r == .dha then .dh else .d],.aa,[]⟩

def code : B126.Phone → Char
  | .p phoneme => B175.code phoneme
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

structure Shape where
  copy : Text
  rest : Text
  last : Char
  deriving DecidableEq, Repr

def splitAt (n : Nat) (xs : B126.Form) : Option Shape := do
  let text := xs.map code
  let radical := text.drop n
  let finalSound ← radical.getLast?
  return ⟨text.take n,radical.dropLast,finalSound⟩

def shlu : CopyStem.Context := {outside := .shlu}

def unpack (p : CopyStem.Trace × B126.Form) :=
  splitAt p.1.2.2.2.length p.2

def surfaces (r : Root) (x : B062.Imperative) : List Shape :=
  match route r x with
  | .slu => (CopyStem.pipeline.run (shlu,.root 0 (host r))).filterMap unpack
  | .luk => (splitAt 0 (CopyStem.render (host r).text)).toList
  | _ => []

def give : Shape := ⟨['d','a'],['d'],'A'⟩
def place : Shape := ⟨['D','a'],['D'],'A'⟩
def cut : Shape := ⟨[],['d'],'A'⟩

-- connects: Panini.Whole.CopyStem | Panini.Certified.RootChanges | exposed | Only ślu supplies the shortened first occurrence, whereas adādi luk exposes dā unaccompanied.
theorem exposed (r : Root) (x : B062.Imperative) :
    surfaces r x = match r with
      | .«ḍudāñ» => [give]
      | .«ḍudhāñ» => [place]
      | .«dāp» => [cut]
      | _ => [] := by
  have ok : CopyStem.Licensed shlu := .inr ⟨rfl,.inr (.inl rfl)⟩
  unfold surfaces
  rw [route_eq,CopyStem.progress shlu 0 (host r) ok]
  cases r <;> rfl

/-- The negative cases of 6.4.119 in the Nyāsa. -/
theorem obstructed (r : Root) (x : B062.Imperative) :
    Labels.ghu r = true ∧ surfaces r x = [] ↔
      r = .«dāṇ» ∨ r = .«do» ∨ r = .«deṅ» ∨ r = .«dheṭ» := by
  rw [PronounScope.exactGhu.iff_spec,exposed]
  cases r <;> simp [PronounScope.ghuRoots]

def eSite (r : Root) (x : B062.Imperative) (s : Shape) : StemElisions.ECommand :=
  ⟨Labels.ghu r,false,s.copy,s.rest,s.last,following x,s.rest ++ ['e']⟩

def longSite (r : Root) (x : B062.Imperative) (s : Shape) (tail : Text) :
    StemElisions.Long :=
  {left := s.copy ++ s.rest,last := s.last,abhyasta := !s.copy.isEmpty,
   ghu := Labels.ghu r,following := following x,out := s.copy ++ s.rest ++ tail}

inductive Move where
  | eraseAndE | longI | dropA | preserve
  deriving DecidableEq, Repr

def edit (r : Root) (x : B062.Imperative) (s : Shape) : Move × Text :=
  let e := eSite r x s
  let i := longSite r x s ['I']
  let a := longSite r x s []
  if StemElisions.commandE e then (.eraseAndE,e.out)
  else if StemElisions.runFinal StemElisions.longI [['I']] i then (.longI,i.out)
  else if StemElisions.runFinal StemElisions.longSite [[]] a then (.dropA,a.out)
  else (.preserve,s.copy ++ s.rest ++ [s.last])

theorem weak : StemElisions.Weak (following (hi false)) := by
  refine ⟨rfl,Or.inr ?_⟩
  rw [(Directive.inherited false).2]
  decide

-- connects: Panini.Certified.PronounScope | Panini.Certified.StemElisions | candidates | Derive the e proposal, its rival ī and the base ā loss at one and the same exposed boundary from lexical identity and the actual shortened copy.
theorem candidates (r : Root) (s : Shape) :
    (StemElisions.commandE (eSite r (hi false) s) = true ↔ PronounScope.ghuRoots r) ∧
    (StemElisions.runFinal StemElisions.longI [['I']] (longSite r (hi false) s ['I']) = true ↔
      s.copy ≠ [] ∧ s.last = 'A' ∧ ¬ PronounScope.ghuRoots r) ∧
    (StemElisions.runFinal StemElisions.longSite [[]] (longSite r (hi false) s []) = true ↔
      s.copy ≠ [] ∧ s.last = 'A') := by
  have no : Labels.ghu r = false ↔ ¬ PronounScope.ghuRoots r := by
    rw [← PronounScope.exactGhu.iff_spec]
    simp
  have tag : (following (hi false)).tag = .hi := rfl
  simp [StemElisions.exactCommandE.iff_spec,StemElisions.CommandE,
    StemElisions.exactLongI.iff_spec,StemElisions.LongI,StemElisions.exactDropLong.iff_spec,
    StemElisions.DropLong,StemElisions.LongSite,eSite,longSite,weak,tag,
    Directive.con,PronounScope.exactGhu.iff_spec,no,and_assoc]

theorem winner (r : Root) (s : Shape) :
    edit r (hi false) s =
      if Labels.ghu r then (.eraseAndE,s.rest ++ ['e'])
      else if s.copy ≠ [] ∧ s.last = 'A' then (.longI,s.copy ++ s.rest ++ ['I'])
      else (.preserve,s.copy ++ s.rest ++ [s.last]) := by
  obtain ⟨e,i,a⟩ := candidates r s
  simp only [edit]
  by_cases g : PronounScope.ghuRoots r
  · rw [if_pos (e.mpr g),if_pos ((PronounScope.exactGhu.iff_spec _).mpr g)]
    rfl
  · rw [if_neg (mt e.mp g),if_neg (mt (PronounScope.exactGhu.iff_spec _).mp g)]
    by_cases h : s.copy ≠ [] ∧ s.last = 'A'
    · rw [if_pos (i.mpr ⟨h.1,h.2,g⟩),if_pos h]
      rfl
    · rw [if_neg (mt i.mp (fun z => h ⟨z.1,z.2.1⟩)),if_neg (mt a.mp h),if_neg h]

structure Trace where
  ending : B062.Imperative
  before : Shape
  change : Move
  deriving DecidableEq

def finish (r : Root) (x : B062.Imperative) (s : Shape) : List (Trace × String) :=
  let result := edit r x s
  let boundary : Directive.Site := ⟨.other,s.copy ++ s.rest,s.last,.root⟩
  (Directive.resolve true boundary false x).filterMap fun slot =>
    (Grammar.Phonemes.slpToIAST? (String.mk (result.2 ++ Directive.sounds slot))).map
      (fun w => (⟨x,s,result.1⟩,w))

def run (i : Input) : List (Trace × String) :=
  if i.speech.metrical then [] else
    (Directive.forms i.speech).flatMap fun x =>
      (surfaces i.entry x).flatMap (finish i.entry x)

/-! An independent statement in terms of the request, intermediate
segments, and IAST word. No rule identifiers, ghu flags, decisions on
visibility, or supplied stem variants are inputs. -/

def Direct (r : Root) := r = .«ḍudāñ» ∨ r = .«ḍudhāñ» ∨ r = .«dāp»

def Domain (i : Input) := Eligible i.speech ∧ Direct i.entry

def Reading (i : Input) (t : Trace) (w : String) :=
  Eligible i.speech ∧ t.ending = hi false ∧
    ((i.entry = .«ḍudāñ» ∧ t.before = give ∧ t.change = .eraseAndE ∧ w = "dehi") ∨
     (i.entry = .«ḍudhāñ» ∧ t.before = place ∧ t.change = .eraseAndE ∧ w = "dhehi") ∨
     (i.entry = .«dāp» ∧ t.before = cut ∧ t.change = .preserve ∧ w = "dāhi"))

theorem ordinary (i : Input) :
    run i = if i.speech.metrical then [] else
      if Directive.requests i.speech then (surfaces i.entry (hi false)).flatMap
        (finish i.entry (hi false)) else [] := by
  unfold run
  split
  · rfl
  · rename_i h
    split
    · rename_i a
      rw [Directive.list_forms ((Directive.asks _).mp a),if_neg h]
      simp
    · rename_i a
      simp [Directive.forms,a]

theorem inventory (i : Input) (e : Eligible i.speech) :
    run i = match i.entry with
      | .«ḍudāñ» => [(⟨hi false,give,.eraseAndE⟩,"dehi")]
      | .«ḍudhāñ» => [(⟨hi false,place,.eraseAndE⟩,"dhehi")]
      | .«dāp» => [(⟨hi false,cut,.preserve⟩,"dāhi")]
      | _ => [] := by
  rw [ordinary,e.1,if_neg (by decide : ¬ false = true),if_pos ((Directive.asks _).mpr e.2),
    exposed]
  cases i.entry <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  all_goals simp only [finish,winner] <;> rfl

theorem invalid (i : Input) (n : ¬ Eligible i.speech) : run i = [] := by
  rw [ordinary]
  split
  · rfl
  · rename_i h
    exact if_neg (fun y => n ⟨Bool.eq_false_iff.mpr h,(Directive.asks _).mp y⟩)

-- connects: Panini.Whole.CopyStem | Panini.Certified.StemElisions | sound_complete | Every licensed address reaches precisely the marked hi, pre-edit copy and final word of the direct-contact reading, including the nonghu homophone.
theorem sound_complete (i : Input) (t : Trace) (w : String) :
    (t,w) ∈ run i ↔ Reading i t w := by
  by_cases e : Eligible i.speech
  · rw [inventory i e]
    cases t
    cases h : i.entry <;> simp [Reading,e,h,and_assoc]
  · simp [invalid i e,Reading,e]

theorem progress (i : Input) : Domain i ↔ ∃ t w, Reading i t w := by
  constructor
  · rintro ⟨e,h⟩
    rcases h with a | a | a
    · exact ⟨⟨hi false,give,.eraseAndE⟩,"dehi",e,rfl,.inl ⟨a,rfl,rfl,rfl⟩⟩
    · exact ⟨⟨hi false,place,.eraseAndE⟩,"dhehi",e,rfl,.inr (.inl ⟨a,rfl,rfl,rfl⟩)⟩
    · exact ⟨⟨hi false,cut,.preserve⟩,"dāhi",e,rfl,.inr (.inr ⟨a,rfl,rfl,rfl⟩)⟩
  · rintro ⟨_,_,e,_,h⟩
    exact ⟨e,h.imp And.left (Or.imp And.left And.left)⟩

def grammar : Pass Input Trace String :=
  ⟨Domain,Reading,run,sound_complete,progress⟩

theorem productive (i : Input) : grammar.run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

theorem words_iff (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Eligible i.speech ∧
      ((i.entry = .«ḍudāñ» ∧ w = "dehi") ∨
       (i.entry = .«ḍudhāñ» ∧ w = "dhehi") ∨
       (i.entry = .«dāp» ∧ w = "dāhi")) := by
  rw [grammar.realizes]
  change (∃ t, Reading i t w) ↔ _
  constructor
  · rintro ⟨_,e,_,h⟩
    exact ⟨e,h.imp (fun a => ⟨a.1,a.2.2.2⟩)
      (Or.imp (fun a => ⟨a.1,a.2.2.2⟩) (fun a => ⟨a.1,a.2.2.2⟩))⟩
  · rintro ⟨e,⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩⟩
    · exact ⟨⟨hi false,give,.eraseAndE⟩,e,rfl,.inl ⟨a,rfl,rfl,rfl⟩⟩
    · exact ⟨⟨hi false,place,.eraseAndE⟩,e,rfl,.inr (.inl ⟨a,rfl,rfl,rfl⟩)⟩
    · exact ⟨⟨hi false,cut,.preserve⟩,e,rfl,.inr (.inr ⟨a,rfl,rfl,rfl⟩)⟩

-- connects: Panini.Whole.Directive | Panini.Whole.HiMarks | retained_marker | Recover the actual agreement and effective ṅ marking from every successful word.
theorem retained_marker {i : Input} {t : Trace} {w : String} (p : (t,w) ∈ grammar.run i) :
    Agreement.CertifiedChoice i.speech.actor i.speech.associate .parasmai Directive.sip ∧
    (following t.ending).sounds = ['h','i'] ∧ (following t.ending).marks = ['N'] := by
  obtain ⟨e,h,_⟩ := (sound_complete i t w).mp p
  have live : t.ending ∈ Directive.forms i.speech :=
    (Directive.choices ..).mpr ⟨e.2,.inl h⟩
  obtain ⟨a,_,_,b,c⟩ := Directive.marked i.speech t.ending live
  exact ⟨a,b,by rw [c,h]; rfl⟩

/-- One finite address selection, one class decision, at most one
two-pass copy, one competition, and the finite slot resolver. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 1 := by
  change (run i).length ≤ 1
  by_cases e : Eligible i.speech
  · rw [inventory i e]
    cases i.entry <;> decide
  · rw [invalid i e]
    decide

def order : Speech := ⟨10,.injunction,⟨1,1⟩,some ⟨.yusmad,1,.understood⟩,false⟩

theorem homophones :
    grammar.outputs ⟨.«ḍudāñ»,order⟩ = ["dehi"] ∧
    grammar.outputs ⟨.«ḍudhāñ»,order⟩ = ["dhehi"] ∧
    grammar.outputs ⟨.«dāp»,order⟩ = ["dāhi"] ∧
    "dehi" ∉ grammar.outputs ⟨.«dāp»,order⟩ ∧
    "dadehi" ∉ grammar.outputs ⟨.«ḍudāñ»,order⟩ := by decide

theorem controls :
    grammar.outputs ⟨.«dāṇ»,order⟩ = [] ∧
    grammar.outputs ⟨.«dheṭ»,order⟩ = [] ∧
    grammar.outputs ⟨.«do»,order⟩ = [] ∧
    grammar.outputs ⟨.«deṅ»,order⟩ = [] ∧
    grammar.outputs ⟨.daip,order⟩ = [] ∧
    grammar.outputs ⟨.«ḍudāñ»,{order with actor := ⟨1,2⟩}⟩ = [] ∧
    grammar.outputs ⟨.«ḍudāñ»,{order with associate := some ⟨.yusmad,2,.understood⟩}⟩ = [] ∧
    grammar.outputs ⟨.«ḍudāñ»,{order with metrical := true}⟩ = [] := by decide

end Panini.Whole.GhuScope
