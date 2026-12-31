import Panini.Whole.Address
import Panini.Whole.StriyaSlot
import Panini.Whole.Attachment
import Panini.Derivation.CraftNouns
import Panini.Certified.KrtFormation
import Panini.Certified.Relations
import Panini.Certified.VerbAlternation
import Panini.Certified.VowelStrength

/-!
# Calling one woman who practises singing as a craft

The Kāśikā explicitly gives gāthakaḥ, gāthikā and gāyanaḥ, gāyanī.
Nyāsa at 146 distinguishes gai from gāṅ of motion, and at 147 explains
the status of ṇyuṭ and the feminine ṅīp.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.147.htm

CraftNouns already supplies both stems and the feminine histories. Here
the addressed token identifies the participant whose independence and
craft have to license the proposal. We carry both histories into a new
case. The two calls **gāthike** and **gāyani** are predictions.

* Kāśikā on the principal participant and on ordinary cardinal number,
  and Nyāsa on the designation of the ending itself
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.49.htm
* Kāśikā on intrinsic feminine ī, the āp vocative (he khaṭve), nadī
  shortening (he kumāri), and the explicit exclusion of guṇa for this i
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.3.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.106.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.107.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.108.htm
* Bālamanoramā at 106 explains the order. After the vowel change,
  apply the Kāśikā's consonant loss after e or a short vowel
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.69.htm

One bare root in an analysed event. Token IDs also identify the referent
in this window. The speaker's controls, occupational records, feminine
reference, cardinality and speech acts are supplied. No inference of a
profession from frequency. No mother term, root-final glide class,
compounding, accent, Vedic variation, other numbers, or external sandhi.
The only SLP1 body passed on from ṇyuṭ is gAyan. Elsewhere use IAST.
All scans are structural on finite evidence. Two primary proposals each
feed a single, nonrecursive vowel change, grade test and deletion.
-/

namespace Panini.Whole.SingerStem

open Batch Certified Derivation
open KrtFormation (assemble singer Parses)

structure Input where
  key : String
  event : B015.Scene
  crafts : List (Nat × String)
  women : List Nat
  speech : Address.Acts
  count : Nat

def Singer (x : Input) :=
  x.key = "gai.sing" ∧ Relations.Principal x.event x.speech.target ∧
    (x.speech.target,x.key) ∈ x.crafts

def Called (x : Input) :=
  x.speech.target ∈ x.women ∧ Genitives.Addressee x.speech ∧ x.count = 1

def Domain (x : Input) := Singer x ∧ Called x

def verb (x : Input) : KrtFormation.Input :=
  { key := x.key
    features := if Relations.agentRun ⟨x.event,x.speech.target,[.kartr]⟩ &&
      x.crafts.contains (x.speech.target,x.key) then [.artisan] else [] }

inductive Branch where
  | thakan | nyut
  deriving DecidableEq, Repr

def Branch.krt : Branch → B039.Krt
  | .thakan => .thakan
  | .nyut => .nyut

def candidate (x : Input) (b : Branch) : KrtFormation.Query :=
  ⟨verb x,assemble (verb x) .agent (CraftNouns.label b.krt)⟩

def granted (x : Input) (b : Branch) :=
  KrtFormation.run (singer "thakan") (candidate x b) ||
  KrtFormation.run (singer "ṇyuṭ") (candidate x b)

-- connects: Panini.Certified.Relations | Panini.Certified.KrtFormation | grants | Only the principal participant's own occupational evidence can support either marked proposal.
theorem grants (x : Input) (b : Branch) : granted x b = true ↔ Singer x := by
  have own : Parses (candidate x b) .agent "thakan" ∨ Parses (candidate x b) .agent "ṇyuṭ" := by
    cases b
    · exact .inl ((KrtFormation.parses_iff ..).mp rfl)
    · exact .inr ((KrtFormation.parses_iff ..).mp rfl)
  rw [granted,Bool.or_eq_true,KrtFormation.exactSinger.iff_spec,
    KrtFormation.exactOtherSinger.iff_spec,← and_or_left,← and_or_left,and_iff_left own]
  simp [candidate,verb,Relations.exactAgent.iff_spec,Relations.agentSpec,
    List.contains_iff_mem,Singer]

/-- The āp body includes the edited i before k. The ṅīp body retains
the internal SLP1 spelling for the whole-stem shortening test. -/
inductive Site where
  | ap (body : String)
  | ngi (left : List Char)
  deriving DecidableEq, Repr

def Site.base : Site → Striya.Base
  | .ap body => ⟨body ++ "ā",.tap⟩
  | .ngi left => ⟨CraftNouns.iast left ++ "ī",.ngip⟩

def splitStem (t : CraftNouns.Trace) (s : String) : Option Site :=
  match CraftNouns.route t, s.toList.reverse with
  | .tap, 'ā' :: back => some (.ap (String.mk back.reverse))
  | .ngip, 'ī' :: _ =>
    let z := Site.ngi t.joined.dropLast
    if z.base.body = s then some z else none
  | _,_ => none

def formed (b : Branch) : List Site :=
  (CraftNouns.build .sing b.krt).flatMap fun t =>
    (CraftNouns.female t).filterMap (splitStem t)

def witness : Branch → Site
  | .thakan => .ap "gāthik"
  | .nyut => .ngi "gAyan".toList

theorem handoff (b : Branch) : formed b = [witness b] := by
  cases b <;> rfl

def issue (x : Input) (z : Site) :=
  let q := Address.call x.speech .sg
  x.women.contains x.speech.target && Address.calling q &&
    Nominal.acceptsNumber .nom x.count .sg && Address.singular q &&
    (Striya.ending z.base .nom .sg).contains q.affix && Address.strip q.affix

-- connects: Panini.Whole.Address | Panini.Whole.StriyaSlot | issued | The same designated singular su must occur in the actual feminine stem's inflection and leave s after marker loss.
theorem issued (x : Input) (z : Site) : issue x z = true ↔ Called x := by
  have basis : Feminines.Nominal z.base.source := by
    cases z <;> simp [Site.base,Feminines.Nominal]
  have affix : (Address.call x.speech .sg).affix = B063.sup .nom .sg := rfl
  simp [issue,Address.admits,Address.single,Nominal.number_iff,Nominal.Numbered,
    List.contains_iff_mem,Striya.ending_iff,basis,Address.stripped,affix,Called,
    and_assoc,and_left_comm,and_comm]

def offer (x : Input) (b : Branch) : List (Branch × Site) :=
  if granted x b then
    ((formed b).filter (issue x)).map (b,·)
  else []

def sites (x : Input) := offer x .thakan ++ offer x .nyut

theorem offer_iff (x : Input) (b r : Branch) (z : Site) :
    (r,z) ∈ offer x b ↔ Domain x ∧ b = r ∧ z = witness b := by
  simp [offer,List.mem_ite_nil_right,handoff,grants,issued,Domain,and_assoc,
    eq_comm (a := witness b)]

-- connects: Panini.Certified.KrtFormation | Panini.Derivation.CraftNouns | sites_iff | The attested alternatives feed the marked feminine contact at the very participant's address.
theorem sites_iff (x : Input) (b : Branch) (z : Site) :
    (b,z) ∈ sites x ↔ Domain x ∧ z = witness b := by
  cases b <;> simp [sites,offer_iff]

def primary : Pass Input Branch Site where
  accepts := Domain
  allows x b z := Domain x ∧ z = witness b
  run := sites
  checked := sites_iff
  progress _ := ⟨fun h => ⟨.thakan,_,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-! The following pass takes a feminine stem already at singular address
with marker-free s pending. Its only varying context is before the final
vowel. Neither source is a mother term. -/

def designation (left : List Char) : Bases.Stem :=
  { key := (Site.ngi left).base.body, gender := .fixedFem,
    next := .sup (Nominal.cellIndex .nom .sg), propose := .grantNadi }

def shortSite (left : List Char) : VerbAlternation.Address :=
  { left := left, vowel := 'I', inf := VerbAlternation.first, addressed := true,
    nadi := Bases.submit Bases.initialNadi [.grantNadi] (designation left),
    out := left ++ ['i'] }

def apSite : VowelStrength.Query :=
  { last := .aa, ending := .sg .sambuddhi, history := .ap, right := [.s],
    gender := .feminine, proposed := VowelStrength.change .e }

inductive Vowel where
  | e | i
  deriving DecidableEq, Repr

structure Edit where
  vowel : Vowel
  shortened : Bool
  deriving DecidableEq, Repr

def edit : Site → Option Edit
  | .ap _ => if VowelStrength.addressE apSite then some ⟨.e,false⟩ else none
  | .ngi left => if VerbAlternation.callRun (shortSite left) then some ⟨.i,true⟩ else none

def required : Site → Edit
  | .ap _ => ⟨.e,false⟩
  | .ngi _ => ⟨.i,true⟩

-- connects: Panini.Certified.Bases | Panini.Certified.VerbAlternation | changed | The actual feminine in ī establishes the nadī premise for shortening before deletion, with e on the separate āp path.
theorem changed (z : Site) : edit z = some (required z) := by
  cases z with
  | ap body =>
    have h : VowelStrength.addressE apSite = true :=
      (VowelStrength.exactAddress.iff_spec _).mpr ⟨rfl,⟨rfl,rfl⟩,rfl⟩
    rw [edit,if_pos h]
    rfl
  | ngi left =>
    have n : (shortSite left).nadi = true := by
      apply (Bases.exactNadi.iff_spec (designation left)).mpr
      exact ⟨⟨⟨(CraftNouns.iast left).toList,.inl rfl⟩,rfl⟩,rfl⟩
    have h : VerbAlternation.callRun (shortSite left) = true :=
      (VerbAlternation.exactCall.iff_spec _).mpr ⟨rfl,rfl,.inr ⟨n,.inl ⟨rfl,rfl⟩⟩⟩
    rw [edit,if_pos h]
    rfl

def gradeSite (e : Edit) : VowelStrength.Query :=
  { last := if e.vowel == .i then .i else .other, ending := .sg .sambuddhi,
    history := if e.shortened then .shortened107 else .other,
    gender := .feminine, right := [.s], proposed := VowelStrength.change .e }

def resolve (e : Edit) :=
  if VowelStrength.addressGrade (gradeSite e) then Vowel.e else e.vowel

/-- An ordinary short i would change. The just-created i cannot. -/
theorem priority (e : Edit) :
    resolve e = .i ↔ e.vowel = .i ∧ e.shortened = true := by
  have test : VowelStrength.addressGrade (gradeSite e) = true ↔
      e.vowel = .i ∧ e.shortened = false := by
    rw [VowelStrength.exactAddressGrade.iff_spec]
    rcases e with ⟨v,h⟩
    cases v <;> cases h <;>
      simp [gradeSite,VowelStrength.addressGradeSpec,VowelStrength.Graded,
        VowelStrength.Grade,VowelStrength.Optionally,VowelStrength.change]
  rcases e with ⟨v,h⟩
  cases v <;> cases h <;> simp [resolve,test]

def Vowel.sound : Vowel → B126.Phone
  | .e => .p .e
  | .i => .p .i

def Vowel.text : Vowel → String
  | .e => "e"
  | .i => "i"

def loss (v : Vowel) : LexicalChanges.LossSite :=
  ⟨[],v.sound,.neither,.su,true,.p .s,[],[v.sound]⟩

def Site.body : Site → String
  | .ap body => body
  | .ngi left => CraftNouns.iast left

def finish (z : Site) : List (Edit × String) :=
  (edit z).toList.filterMap fun e =>
    let v := resolve e
    if LexicalChanges.loss69 (loss v) then some (e,z.body ++ v.text) else none

def result : Site → String
  | .ap body => body ++ "e"
  | .ngi left => CraftNouns.iast left ++ "i"

-- connects: Panini.Certified.VowelStrength | Panini.Certified.LexicalChanges | finish_eq | Both e and the protected short i delete the consonant of su, after settling the grade of the new contact.
theorem finish_eq (z : Site) : finish z = [(required z,result z)] := by
  have drop (v : Vowel) : LexicalChanges.loss69 (loss v) = true := by
    rw [LexicalChanges.exactAddress.iff_spec]
    cases v
    · exact ⟨rfl,.inl rfl,by decide,rfl⟩
    · exact ⟨rfl,.inr (.inr (by decide)),by decide,rfl⟩
  have keep : resolve (required z) = (required z).vowel := by
    cases z with
    | ngi => exact (priority _).mpr ⟨rfl,rfl⟩
    | ap body =>
      have h : resolve (required (.ap body)) ≠ .i := by simp [Ne,priority,required]
      cases e : resolve (required (.ap body)) with
      | e => rfl
      | i => exact (h e).elim
  rw [finish,changed]
  simp only [Option.toList_some,List.filterMap_cons,List.filterMap_nil,keep,drop,if_true]
  cases z <;> rfl

def address : Pass Site Edit String where
  accepts _ := True
  allows z e w := e = required z ∧ w = result z
  run := finish
  checked z e w := by rw [finish_eq,List.mem_singleton,Prod.mk.injEq]
  progress z := ⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => trivial⟩

theorem safe : primary.Feeds address := fun _ _ _ _ => trivial

def grammar := primary.chain address safe

theorem continues {x : Input} {b : Branch} {z : Site} (h : (b,z) ∈ sites x) :
    ∃ e w, ((b,z,e),w) ∈ grammar.run x :=
  primary.continues address safe h

def call : Branch → String
  | .thakan => "gāthike"
  | .nyut => "gāyani"

theorem histories (x : Input) (b : Branch) (z : Site) (e : Edit) (w : String) :
    ((b,z,e),w) ∈ grammar.run x ↔
      Domain x ∧ z = witness b ∧ e = required (witness b) ∧ w = call b := by
  rw [grammar.checked]
  change (Domain x ∧ z = witness b) ∧ e = required z ∧ w = result z ↔ _
  have word : result (witness b) = call b := by cases b <;> rfl
  constructor
  · rintro ⟨⟨a,rfl⟩,rfl,rfl⟩
    exact ⟨a,rfl,rfl,word⟩
  · rintro ⟨a,rfl,rfl,rfl⟩
    exact ⟨⟨a,rfl⟩,rfl,word.symm⟩

/-- Two different people can be called by the same form. The form
still recovers the same primary suffix and feminine history. -/
theorem readback {x y : Input} {p q : Branch × Site × Edit} {w : String}
    (hp : (p,w) ∈ grammar.run x) (hq : (q,w) ∈ grammar.run y) : p = q := by
  obtain ⟨a,z,e⟩ := p
  obtain ⟨b,t,f⟩ := q
  obtain ⟨_,rfl,rfl,rfl⟩ := (histories ..).mp hp
  obtain ⟨_,rfl,rfl,h⟩ := (histories ..).mp hq
  have same : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rw [same]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.VerbAlternation | sound_complete | Recover both and only the predicted calls from independent participant, craft and discourse evidence.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ (w = "gāthike" ∨ w = "gāyani") := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,histories]
  constructor
  · rintro ⟨b,_,_,_,⟨h,_,_,rfl⟩,rfl⟩
    exact ⟨h,by cases b <;> simp [call]⟩
  · rintro ⟨d,rfl|rfl⟩
    · exact ⟨.thakan,_,_,_,⟨d,rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨.nyut,_,_,_,⟨d,rfl,rfl,rfl⟩,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x :=
  ⟨fun h => ⟨_,(sound_complete x _).mpr ⟨h,.inl rfl⟩⟩,
    fun ⟨w,h⟩ => ((sound_complete x w).mp h).1⟩

theorem both (x : Input) (h : Domain x) :
    grammar.outputs x = ["gāthike","gāyani"] := by
  have single (b : Branch) : offer x b = [(b,witness b)] := by
    simp [offer,(grants x b).mpr h.1,handoff,(issued x _).mpr h.2]
  have ready : primary.outputs x = [witness .thakan,witness .nyut] := by
    change (sites x).map Prod.snd = _
    rw [sites,single,single]
    rfl
  rw [grammar,Pass.outputs_chain,ready]
  change ((finish _).map Prod.snd ++ ((finish _).map Prod.snd ++ [])) = _
  rw [finish_eq,finish_eq]
  rfl

theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  by_cases h : Domain x
  · rw [both x h]; decide
  · have no : grammar.run x = [] :=
      Classical.byContradiction fun h' => h ((grammar.productive x).mpr h')
    simp [Pass.outputs,no]

def sample : Input :=
  {key := "gai.sing",event := {participants := [4,5],controls := [(4,5)]},
   crafts := [(4,"gai.sing"),(5,"gai.sing")],women := [4,5],
   speech := ⟨4,[(.call,4),(.mention,5)]⟩,count := 1}

theorem predictions :
    grammar.outputs sample = ["gāthike","gāyani"] ∧ "gāyane" ∉ grammar.outputs sample := by
  have h : Domain sample := (primary.productive sample).mpr (by decide)
  rw [both sample h]
  decide

theorem controls :
    grammar.outputs {sample with speech := ⟨5,[(.call,5)]⟩} = [] ∧
    grammar.outputs {sample with crafts := [(5,"gai.sing")]} = [] ∧
    grammar.outputs {sample with women := [5]} = [] ∧
    grammar.outputs {sample with speech := ⟨4,[(.mention,4),(.call,5)]⟩} = [] ∧
    grammar.outputs {sample with count := 2} = [] ∧
    grammar.outputs {sample with key := "gāṅ.move", crafts := [(4,"gāṅ.move")]} = [] ∧
    resolve ⟨.i,false⟩ = .e ∧ resolve ⟨.i,true⟩ = .i := by decide

end Panini.Whole.SingerStem
