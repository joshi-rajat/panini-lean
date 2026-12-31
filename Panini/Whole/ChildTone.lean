import Panini.Whole.WordRetro
import Panini.Whole.EndTone

/-!
# Which syllable of putra carries the peak?

Kāśikā (Puṣpā), keyed by sūtra. In 6.2.132 compare dāmaka, kaunaṭi
and the feminine vātsī. At 133 a teacher includes a particular person
named as such (Śākaṭāyana). The prohibition explicitly restores the
compound-final peak. The very same passage refers the junctions of
hotṛ and bhrātṛ to 6.3.23, whose counterexample is ācārya.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
At 8.3.41 the joint substitute does not license automatic ṣ. The
Kāśikā uses the citation of bhrātuṣputra in 8.3.48 to establish this.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
For 2.3.50, 2.2.8, 6.1.111 and the default in 6.1.223 see
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

Scope is the joined reading only, singular genitive dependent 0 and
putra 1, ordinary residual relation between distinct referents. The
seven citations stand for the readings just specified. Assume the
neutral kinship use, the visible as of ṅas, no further stem edits or
competing accent grounds. We return SLP1 stems and primary pitch only.
Write ordinary visarga H, abstracting from upadhmānīya. The junction
calculation preserves the number of vowels, proved below, so late
consonant changes cannot supply an earlier accent condition.

WordRetro handles a different second member, svasṛ. Here the internal
ending is obligatory or absent. Unlike EndTone's śālā and kanthā,
the absolute pitch depends on the first member's gender and designation.
No claim about independent phrases, other putra uses or 6.2.134–138.
-/
namespace Panini.Whole.ChildTone

open Batch Certified
open B132 (Pattern acute nuclei)
open Grammar.Phonemes (slp)
open Integration.Nasal (spell)

inductive Parent where
  | damaka | kaunati | vatsi | acarya | sakatayana | hotr | bhratr
  deriving DecidableEq

def Parent.phones : Parent → B163.Stem
  | .damaka => [.listed .d,.aa,.listed .m,.listed .a,.listed .k,.listed .a]
  | .kaunati => [.listed .k,.listed .au,.listed .n,.listed .a,.listed .«ṭ»,.listed .i]
  | .vatsi => [.listed .v,.aa,.listed .t,.listed .s,.ii]
  | .acarya => [.aa,.listed .c,.aa,.listed .r,.listed .y,.listed .a]
  | .sakatayana => [.listed .«ś»,.aa,.listed .k,.listed .a,.listed .«ṭ»,.aa,
      .listed .y,.listed .a,.listed .n,.listed .a]
  | .hotr => [.listed .h,.listed .o,.listed .t,.listed .«ṛ»]
  | .bhratr => [.listed .bh,.listed .r,.aa,.listed .t,.listed .«ṛ»]

def Parent.role : Parent → B145.Role
  | .hotr | .acarya | .sakatayana => .learning
  | .bhratr => .kin
  | _ => .other

def Parent.titles : Parent → List FinalAccent.Designation
  | .acarya | .sakatayana => [.teacher]
  | .hotr => [.officiant]
  | .bhratr => [.parentalKin]
  | _ => []

structure Input where
  parent : Parent
  links : Residual.Edges

def Eligible (x : Input) := Residual.Connects x.links 0 1

def site (p : Parent) : Retention.Site :=
  ⟨spell p.phones,"putra",.sg,p.role,.kin,false⟩

def ending : Parent → Option String
  | .hotr | .bhratr => some "ṅas"
  | _ => none

def joined (x : Input) :=
  (Residual.routes x.links (spell x.parent.phones) "putra" .sg).contains
    (.join .tatpurusa [0,1])

def forms (x : Input) :=
  if joined x then Retention.choices (site x.parent) else []

theorem joined_iff (x : Input) : joined x = true ↔ Eligible x := by
  simp [joined,Residual.routes_iff,Eligible]

theorem resolve (p : Parent) : Retention.choices (site p) = [ending p] := by
  have k : Retention.keep (site p) = true ↔ ending p = some "ṅas" := by
    rw [Retention.keep_iff,Retention.Keep,← Retention.pair_iff]
    cases p <;> decide
  have d : Retention.drop (site p) = true ↔ ending p = none := by
    rw [Retention.drop_iff,Retention.Drop,← Retention.pair_iff,Retention.Special]
    cases p <;> decide
  simp only [Retention.choices,k,d]
  cases p <;> rfl

-- connects: Panini.Whole.Residual | Panini.Whole.Retention | forms_iff | Only a supported genitive licenses a compound and its member identities then fix the internal ending.
theorem forms_iff (x : Input) (a : Option String) :
    a ∈ forms x ↔ Eligible x ∧ a = ending x.parent := by
  simp [forms,List.mem_ite_nil_right,resolve,joined_iff]

/-! Only the retained ṅas branch reaches this contact. The record
identifies the single internal junction of the cited lexical compound. -/

def contact (vowel : Sound) : Sibilants.Contact :=
  {Sibilants.propose .visarga (Sibilants.lit .p) (Sibilants.lit .«ṣ») with
   before := [Sibilants.lit vowel], after := some (Sibilants.lit .u)}

def ordinary (p : Parent) (vowel : Sound) :=
  Sibilants.nonSuffix
    {c := contact vowel, entry := spell p.phones, following := "putra",
     origin := .jointR, relation := .compound}

def records (p : Parent) : List Sibilants.GanaRecord :=
  if spell p.phones = "bhrātṛ" then [⟨"kaskādi",0,1⟩] else []

def exceptional (p : Parent) (vowel : Sound) :=
  Sibilants.kaska ⟨contact vowel,records p,0,1⟩

theorem joint_excluded (p : Parent) (vowel : Sound) : ordinary p vowel = false := by
  rw [← Bool.not_eq_true, ordinary,Sibilants.exactNonSuffix.iff_spec]
  exact fun h => h.2.2.1 rfl

theorem lexical_iff (p : Parent) : exceptional p .u = true ↔ p = .bhratr := by
  have h : Sibilants.AfterH (contact .u) :=
    ⟨⟨rfl,rfl,rfl⟩,.inr (.inl rfl)⟩
  have vowel : Sibilants.InBefore (contact .u) := ⟨_,rfl,.u,rfl,by decide⟩
  have k : Sibilants.Output (contact .u) (Sibilants.lit .«ṣ») := rfl
  simp only [exceptional,Sibilants.exactKaska.iff_spec,Sibilants.KaskaSpec,
    h,vowel,k,← Sibilants.record_iff,and_self,true_or,true_and,and_true]
  cases p <;> decide

def breath (p : Parent) (vowel liquid : Sound) : Pause.VisargaQuery :=
  let body := (spell (p.phones.dropLast ++ [.listed vowel])).toList
  ⟨body,if liquid == .r then .r else .l,.across B191.pa,body ++ ['ḥ']⟩

def boundary (p : Parent) (vowel liquid : Sound) : Option String :=
  if Pause.visargaRun (breath p vowel liquid) then
    some (slp (p.phones.dropLast ++ [.listed vowel]) ++
      if ordinary p vowel || exceptional p vowel then "z" else "H")
  else none

def realize (p : Parent) : Option String → Option String
  | none => some (slp p.phones)
  | some a => (WordRetro.reduceCase a).bind fun ur => boundary p ur.1 ur.2

/-- A comparison against the independently transcribed first portions
of the two cited aluk examples. Bare members keep all their phones. -/
def left : Parent → String
  | .hotr => "hotuH"
  | .bhratr => "BrAtuz"
  | p => slp p.phones

-- connects: Panini.Whole.WordRetro | Panini.Certified.Sibilants | written | The joint ur source surviving loss of s cannot trigger the regular ṣ rule, leaving the lexical bhrātṛ exception decisive.
theorem written (p : Parent) : realize p (ending p) = some (left p) := by
  have h := (Pause.exactVisarga.iff_spec (breath p .u .r)).mpr
    ⟨.inl rfl,.inr (.inl ⟨B191.pa,rfl,.inl ⟨.labial,false,rfl⟩⟩),rfl⟩
  have a : realize p (some "ṅas") = some (slp (p.phones.dropLast ++ [.listed .u]) ++
      if p = .bhratr then "z" else "H") := by
    simp [realize,WordRetro.reduced,boundary,h,joint_excluded,lexical_iff]
  cases p with
  | hotr | bhratr => exact a
  | _ => rfl

def width (p : Parent) := nuclei (slp p.phones)

theorem conserved (p : Parent) : nuclei (left p) = width p ∧ 0 < width p := by
  cases p <;> decide

def frame (p : Parent) (w : String) : FinalAccent.Frame :=
  {left := ⟨spell p.phones,{lexical := .low},List.replicate (nuclei w - 1) {lexical := .low}⟩
   right := ⟨"putra",{lexical := .low},[{lexical := .low}]⟩
   kind := .tatpurusa, sourceCase := .genitive, living := true
   firstGender := if p = .vatsi then .feminine else .masculine
   designations := p.titles}

def inner (w : String) := acute (nuclei w) 1
def last (w : String) := acute (nuclei w + 1) 0

def candidate (p : Parent) (w : String) :=
  FinalAccent.run .rightFirst FinalAccent.son ⟨frame p w,(inner w).map EndTone.fTone⟩

def veto (p : Parent) (w : String) :=
  FinalAccent.run .rightLast FinalAccent.sonBlock ⟨frame p w,(last w).map EndTone.fTone⟩

def base (w : String) :=
  AccentRemainders.compound ⟨⟨{base := w ++ "putra"},last w⟩,.elsewhere,"putra",[]⟩

theorem total_vowels (w : String) : nuclei (w ++ "putra") = nuclei w + 2 := by
  rw [Verse.total]
  rfl

theorem baseline (w : String) : base w = true := by
  rw [base,AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_,?_⟩
  · change nuclei (w ++ "putra") ≠ 0
    rw [total_vowels]
    omega
  · change nuclei (w ++ "putra") - 1 < nuclei (w ++ "putra") + 0
    rw [total_vowels]
    omega
  · change last w = acute (nuclei (w ++ "putra") - 1)
      (nuclei (w ++ "putra") + 0 - (nuclei (w ++ "putra") - 1) - 1)
    rw [total_vowels]
    simp [last]
    congr 1
    omega

def Excluded (p : Parent) :=
  p = .acarya ∨ p = .sakatayana ∨ p = .hotr ∨ p = .bhratr

theorem candidate_iff (p : Parent) : candidate p (left p) = true ↔ p ≠ .vatsi := by
  rw [candidate,FinalAccent.exactSon.iff_spec,FinalAccent.Assign,FinalAccent.pattern_iff]
  unfold FinalAccent.SonSource
  cases p <;> decide

theorem veto_iff (p : Parent) : veto p (left p) = true ↔ Excluded p := by
  have pat : (last (left p)).map EndTone.fTone =
      FinalAccent.score (frame p (left p)) .rightLast := by cases p <;> rfl
  rw [veto,FinalAccent.exactSonBlock.iff_spec,FinalAccent.Assign,FinalAccent.pattern_iff]
  cases p <;>
    simp [pat,FinalAccent.ExcludedParent,FinalAccent.SonSource,frame,Parent.titles,Excluded]

def pitch (p : Parent) (w : String) :=
  if candidate p w && !veto p w then inner w else last w

def Pitch (p : Parent) (t : Pattern) :=
  ((p = .damaka ∨ p = .kaunati) ∧ t = acute (width p) 1) ∨
  ((p = .vatsi ∨ Excluded p) ∧ t = acute (width p + 1) 0)

theorem pitch_iff (p : Parent) (t : Pattern) :
    pitch p (left p) = t ↔ Pitch p t := by
  simp only [pitch,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    candidate_iff,veto_iff,inner,last,(conserved p).1]
  cases p <;> simp [Pitch,Excluded] <;> exact eq_comm

structure Result where
  text : String
  tones : Pattern
  deriving DecidableEq

def finish (p : Parent) (a : Option String) : Option Result := do
  let w ← realize p a
  if base w then some ⟨w ++ "putra",pitch p w⟩ else none

def run (x : Input) :=
  (forms x).filterMap fun a => (finish x.parent a).map fun o => (a,o)

def Reading (x : Input) (a : Option String) (o : Result) :=
  Eligible x ∧ a = ending x.parent ∧
  o.text = left x.parent ++ "putra" ∧ Pitch x.parent o.tones

def witness (p : Parent) : Result := ⟨left p ++ "putra",pitch p (left p)⟩

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.FinalAccent | finish_iff | Resolve the inner accent against its lexical prohibition and the general last vowel of the realized compound.
theorem finish_iff (p : Parent) (o : Result) :
    finish p (ending p) = some o ↔ o.text = left p ++ "putra" ∧ Pitch p o.tones := by
  obtain ⟨s,t⟩ := o
  simp [finish,written,baseline,pitch_iff,eq_comm (a := s)]

-- connects: Panini.Whole.Residual | Panini.Certified.FinalAccent | run_iff | A supported compound and its surviving genitive determine exactly the stem and winning peak in every trace.
theorem run_iff (x : Input) (a : Option String) (o : Result) :
    (a,o) ∈ run x ↔ Reading x a o := by
  simp only [run,List.mem_filterMap,forms_iff,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨b,⟨h,rfl⟩,u,e,rfl,rfl⟩
    exact ⟨h,rfl,(finish_iff ..).mp e⟩
  · rintro ⟨h,rfl,e⟩
    exact ⟨_,⟨h,rfl⟩,o,(finish_iff ..).mpr e,rfl,rfl⟩

theorem progress (x : Input) :
    (ending x.parent,witness x.parent) ∈ run x ↔ Eligible x := by
  rw [run_iff]
  exact ⟨fun e => e.1,fun h => ⟨h,rfl,rfl,(pitch_iff ..).mp rfl⟩⟩

def grammar : Pass Input (Option String) Result where
  accepts := Eligible
  allows := Reading
  run := run
  checked := run_iff
  progress x := by
    simp only [← run_iff]
    exact ⟨fun h => ⟨_,_,(progress x).mpr h⟩,
      fun ⟨a,o,h⟩ => ((run_iff x a o).mp h).1⟩

/-- The finite dependency scan admits at most one genitive on the
joined route. All subsequent functions traverse finite data once
per stage without re-enqueuing a result. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  apply Nat.le_trans (List.length_filterMap_le _ _)
  unfold forms
  rw [resolve]
  split <;> simp

theorem single_peak {x : Input} {a : Option String} {o : Result} (h : (a,o) ∈ run x) :
    o.tones.length = nuclei o.text ∧ o.tones.count .udatta = 1 := by
  obtain ⟨_,_,e,t⟩ := (run_iff ..).mp h
  rw [e,total_vowels,(conserved x.parent).1]
  rcases t with ⟨_,u⟩ | ⟨_,u⟩ <;> rw [u] <;>
    exact ⟨(B132.one_peak ..).1,(B132.one_peak ..).2.2⟩

/-- The retained ending entails a blocked masculine candidate here.
The converse fails for both teacher designations. -/
theorem retained_peak {x : Input} {o : Result} (h : (some "ṅas",o) ∈ run x) :
    candidate x.parent (left x.parent) = true ∧ veto x.parent (left x.parent) = true ∧
    o.tones = acute (width x.parent + 1) 0 := by
  obtain ⟨_,e,_,t⟩ := (run_iff ..).mp h
  rw [candidate_iff,veto_iff]
  cases k : x.parent <;> simp [k,ending,Pitch,Excluded] at e t ⊢ <;> exact t

def exampleOf (p : Parent) : Input := ⟨p,Residual.family⟩

theorem contrast :
    run (exampleOf .damaka) = [(none,⟨"dAmakaputra",[.low,.low,.low,.udatta,.low]⟩)] ∧
    run (exampleOf .acarya) = [(none,⟨"AcAryaputra",[.low,.low,.low,.low,.udatta]⟩)] ∧
    run (exampleOf .hotr) = [(some "ṅas",⟨"hotuHputra",[.low,.low,.low,.udatta]⟩)] ∧
    run (exampleOf .bhratr) = [(some "ṅas",⟨"BrAtuzputra",[.low,.low,.low,.udatta]⟩)] :=
  by decide +kernel

theorem controls :
    run ⟨.damaka,[(⟨2,[.connection]⟩,0),(⟨1,[.connection]⟩,2)]⟩ = [] ∧
    run ⟨.bhratr,[(⟨1,[.connection,.direct .agent]⟩,0)]⟩ = [] ∧
    run (exampleOf .vatsi) = [(none,⟨"vAtsIputra",[.low,.low,.low,.udatta]⟩)] ∧
    (none,⟨"AcAryaputra",[.low,.low,.low,.udatta,.low]⟩) ∉ run (exampleOf .acarya) ∧
    (some "ṅas",⟨"hotuzputra",[.low,.low,.low,.udatta]⟩) ∉ run (exampleOf .hotr) :=
  by decide +kernel

end Panini.Whole.ChildTone
