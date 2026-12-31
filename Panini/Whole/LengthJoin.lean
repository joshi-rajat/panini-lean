import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Grammar.Phonemes
import Panini.Certified.LengthConditions
import Panini.Certified.FirstMembers
import Panini.Certified.SibilantLimits
import Panini.Certified.ClusterChanges

/-!
# Resolving one length site and continuing through suñ and nas

Kāśikā, Puṣpā edition, on 6.3.122–123, 134, 136–137 and the example
abhī ṣu ṇaḥ (Ṛgveda 4.31.3), on suñaḥ and on 8.4.27.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
The edition numbers suñaḥ two lower than the project. We follow the
mantra reading of 134, ṛc for 136 and śiṣṭa usage for 137.

One supplied parse with a short final a, i or u, in immediate contact.
The full unaccented left form supplies the prādi key. Only prādi sources
of nipāta, with no competing karmapravacanīya sense, are in scope.
Action links include the link to the root of a derivative. The suffix
analysis, register, sense, boundary and construction identity are prior
data. For ghañ take the ordinary-language sāda/kāra and just two named
veśādi examples. Exclude other bahulam cases, other independent length
sources, prohibitions and independent word-internal operations. An
uncited residual gives no extra edit. Its records are supplied for the
same analysis before subsequent retroflexion, with the entire right
member and outside context. They cannot undo an explicit short reading.
The other contacts are non-ghañ kāśa (ac or a control), suñ alone or with the supplied substitution
nas for asmad, and the second pieces of keśākeśi and kacākaci.
The SLP1 output stops at the nasal, leaving the final s of nas in place.
No claim of full word formation, accent, ru or visarga.
-/

namespace Panini.Whole.LengthJoin

open Certified
open Batch.B126 (Phone)
open NominalBases (Text w)
open Grammar.Phonemes (from126)
open Integration

inductive Vowel where
  | a | i | u
  deriving DecidableEq

def sound : Vowel → Bool → Phone
  | .a, false => .p .a
  | .a, true => .aa
  | .i, false => .p .i
  | .i, true => .ii
  | .u, false => .p .u
  | .u, true => .uu

def code (v : Vowel) (long : Bool) := Strong.slp (from126 (sound v long))

inductive Next where
  | sada | kara | vesa | rodha
  | kasa (ac : Bool)
  | sun (withNas : Bool)
  | kesi | kaci
  deriving DecidableEq

def right : Next → Text
  | .sada => w "sAda"
  | .kara => w "kAra"
  | .vesa => w "veSa"
  | .rodha => w "roDa"
  | .kasa _ => w "kASa"
  | .sun false => w "su"
  | .sun true => w "sunas"
  | .kesi => w "keSi"
  | .kaci => w "kaci"

def ghan : Next → Bool
  | .sada | .kara | .vesa | .rodha => true
  | _ => false

def free : Next → Bool
  | .vesa | .rodha => true
  | _ => false

def isSu : Next → Bool
  | .sun _ => true
  | _ => false

structure Input where
  front : List Phone
  final : Vowel
  next : Next
  connected : Bool := true
  register : FirstMembers.Register := .ordinary
  action : Particles.Action := ⟨0,.other "",false⟩
  related : List Nat := []
  reference : Particles.Reference := .nonSubstantial
  human : Bool := false
  fabricated : Bool := false
  construction : Nat := 0
  before : Text := []
  after : Text := []
  citations : List (Nat × Text) := []

def token (x : Input) : Stack.Token :=
  { word := Nasal.spell ((x.front ++ [sound x.final false]).map from126)
    related := x.related, reference := x.reference }

def Particle (x : Input) := Stack.Member (token x)
def Preverb (x : Input) := Particle x ∧ x.action.node ∈ x.related

def frontText (x : Input) := x.front.map (fun p => Strong.slp (from126 p))
def form (x : Input) (b : Bool) := frontText x ++ [code x.final b]
def locus (x : Input) (b : Bool) : StemLength.Site :=
  ⟨frontText x,code x.final false,[],form x b⟩

def records (x : Input) : NominalBases.Evidence :=
  ⟨x.construction,x.before,right x.next ++ x.after,x.citations⟩

def Cited (x : Input) :=
  (x.construction, x.before ++ form x true ++ right x.next ++ x.after) ∈ x.citations

theorem cited_iff (x : Input) :
    NominalBases.Attested (records x) (form x true) ↔ Cited x := by
  simp only [NominalBases.Attested,records,Cited,List.append_assoc]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨_,h,rfl,rfl⟩

private theorem length_iff (x : Input) (b : Bool) :
    StemLength.Lengthened (locus x b) ↔ b = true := by
  cases h : x.final <;> cases b <;>
    simp [StemLength.Lengthened,StemLength.Length,locus,form,h,
      show code .a false = 'a' by decide,show code .i false = 'i' by decide,
      show code .u false = 'u' by decide,show code .a true = 'A' by decide,
      show code .i true = 'I' by decide,show code .u true = 'U' by decide]

private theorem retained_iff (x : Input) (b : Bool) :
    (locus x b).result = (locus x b).old ↔ b = false := by
  simp only [locus,StemLength.Site.old,form,List.append_cancel_left_eq,List.cons.injEq,
    and_true]
  cases x.final <;> cases b <;> decide

private theorem can_grade (x : Input) (b : Bool) : StemLength.EitherLength (locus x b) := by
  have h := (length_iff x true).mpr rfl
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,?_⟩
  cases b
  · exact .inl rfl
  · exact .inr he

/-! Two projections of one occurrence preserve the coexistence of
nipāta and upasarga. Both length tests see the same segment proposal. -/

def candidate (x : Input) (role : FirstMembers.Origin) : FirstMembers.Stretch :=
  ⟨{key := (token x).word,front := x.front,last := sound x.final false,
    connected := x.connected,register := x.register,role,
    following := match x.next with
      | .kasa _ => .member "kāśa"
      | .sun _ => .particle "suñ"
      | _ => .other
    derivedWith := if x.next == .kasa true then "ac" else ""},x.front ++ [sound x.final true]⟩

private theorem grade (x : Input) (r : FirstMembers.Origin) :
    FirstMembers.Long (candidate x r) ↔ x.connected = true := by
  have h : FirstMembers.Grade (sound x.final false) (sound x.final true) := by
    cases x.final <;> simp [FirstMembers.Grade,sound]
  exact ⟨fun a => a.1,fun a => ⟨a,_,rfl,h⟩⟩

private theorem ik (x : Input) (r : FirstMembers.Origin) :
    FirstMembers.Ik (candidate x r).s ↔ x.final ≠ .a := by
  change (sound x.final false).radical ∈ [Sound.i,.u,.«ṛ»,.«ḷ»] ↔ _
  cases x.final <;> decide

def shine (x : Input) :=
  FirstMembers.lengthen FirstMembers.shine
    (candidate x (if Stack.marked x.action (token x) then .preverb else .other))

def Shine (x : Input) :=
  x.connected = true ∧ x.final ≠ .a ∧ Preverb x ∧ x.next = .kasa true

-- connects: Panini.Whole.PrefixStack | Panini.Certified.FirstMembers | shine_iff | Require the derivative's own action link and an ik-final prādi before ac kāśa.
theorem shine_iff (x : Input) : shine x = true ↔ Shine x := by
  have m : Stack.marked x.action (token x) = true ↔ Preverb x := Stack.marked_iff ..
  simp only [shine,FirstMembers.exactShine.iff_spec,FirstMembers.Shine,grade,ik]
  cases h : x.next <;> simp [candidate,Shine,h,m]

def mantra (x : Input) :=
  FirstMembers.lengthen FirstMembers.suParticle (candidate x .other)

def Mantra (x : Input) :=
  x.connected = true ∧ (x.register = .rc ∨ x.register = .otherMantra) ∧
    x.final ≠ .a ∧ (∃ b, x.next = .sun b)

theorem mantra_iff (x : Input) : mantra x = true ↔ Mantra x := by
  simp only [mantra,FirstMembers.exactSuParticle.iff_spec,FirstMembers.SuParticle,grade,ik]
  cases h : x.next <;> simp [candidate,FirstMembers.Mantra,Mantra,h]

def verse (x : Input) :=
  FirstMembers.lengthen FirstMembers.verseParticle
    (candidate x (if Stack.registered x.action (token x) then .particle else .other))

def Verse (x : Input) :=
  x.connected = true ∧ x.register = .rc ∧ Particle x

-- connects: Panini.Whole.PrefixStack | Panini.Certified.FirstMembers | verse_iff | An ṛc can lengthen the prādi as a nipāta even without an action link.
theorem verse_iff (x : Input) : verse x = true ↔ Verse x := by
  simp only [verse,FirstMembers.exactVerseParticle.iff_spec,FirstMembers.VerseParticle,grade]
  simp [candidate,Stack.registered_iff,Verse,Particle]

def query (x : Input) (b : Bool) : LengthConditions.Prefix :=
  ⟨x.connected,Stack.marked x.action (token x),locus x b,String.mk (right x.next),
   ghan x.next,x.human,x.fabricated,free x.next,records x⟩

def Ghan (x : Input) (b : Bool) :=
  x.connected = true ∧ Preverb x ∧ x.human = false ∧
    (((x.next = .sada ∨ x.next = .kara) ∧ x.fabricated = b) ∨
       x.next = .vesa ∨ x.next = .rodha)

def offer (x : Input) (b : Bool) := LengthConditions.prefixForm (query x b)

-- connects: Panini.Whole.PrefixStack | Panini.Certified.LengthConditions | offer_iff | Derive both grades of the same marked preverb, tracking sense and the two free heads separately.
theorem offer_iff (x : Input) (b : Bool) : offer x b = true ↔ Ghan x b := by
  have m : Stack.marked x.action (token x) = true ↔ Preverb x := Stack.marked_iff ..
  simp only [offer,LengthConditions.exactPrefix.iff_spec,LengthConditions.PrefixForm,
    query,can_grade,length_iff,retained_iff,m]
  have h : (locus x b).right = [] := rfl
  cases k : x.next <;> simp [h,ghan,free,Ghan,k,right,w]
  all_goals cases b <;> simp

def regular (x : Input) := offer x true || shine x || mantra x || verse x
def Regular (x : Input) := Ghan x true ∨ Shine x ∨ Mantra x ∨ Verse x

theorem regular_iff (x : Input) : regular x = true ↔ Regular x := by
  simp [regular,Regular,offer_iff,shine_iff,mantra_iff,verse_iff,or_assoc]

/-- Only a long result can compete with the cited long spelling. -/
def inventory (x : Input) : List Text :=
  if regular x then [form x true] else []

def supplement (x : Input) :=
  LengthConditions.extra ⟨x.connected,locus x true,inventory x,records x⟩

-- connects: Panini.Certified.FirstMembers | Panini.Certified.LengthConditions | supplement_iff | The residual's ordinary inventory is computed from competing prescriptions at the exact cited site.
theorem supplement_iff (x : Input) :
    supplement x = true ↔ x.connected = true ∧ ¬ Regular x ∧ Cited x := by
  simp only [supplement,LengthConditions.exactResidual.iff_spec,length_iff]
  change (x.connected = true ∧ True ∧ form x true ∉ inventory x ∧
      NominalBases.Attested (records x) (form x true)) ↔ _
  cases h : regular x <;> simp [inventory,h,← regular_iff,cited_iff]

/-! ## The length pass -/

inductive Route where | regular | received | short
  deriving DecidableEq

def Domain (x : Input) :=
  x.connected = true ∧ (ghan x.next = true → x.register = .ordinary)

def inScope (x : Input) :=
  x.connected && (!ghan x.next || x.register == .ordinary)

theorem inScope_iff (x : Input) : inScope x = true ↔ Domain x := by
  cases h : ghan x.next <;> simp [inScope,Domain,h]

/-- The specified ghañ heads have their own distribution. Consult the
open residual only elsewhere. Two regular sources give one long output. -/
def routes (x : Input) : List Route :=
  if inScope x then
    if supplement x && !ghan x.next then [.received]
    else if regular x then
      if offer x false then [.regular,.short] else [.regular]
    else [.short]
  else []

def Licensed (x : Input) (r : Route) :=
  Domain x ∧ match r with
    | .regular => Regular x
    | .received => ¬ Regular x ∧ ghan x.next = false ∧ Cited x
    | .short => (Regular x ∧ Ghan x false) ∨
        (¬ Regular x ∧ ¬ (ghan x.next = false ∧ Cited x))

theorem routes_iff (x : Input) (r : Route) : r ∈ routes x ↔ Licensed x r := by
  by_cases d : Domain x
  · have ok := (inScope_iff x).mpr d
    cases h : regular x
    · have n := mt (regular_iff x).mpr (by simp [h])
      have q := supplement_iff x
      simp only [d.1,n,not_false_eq_true,true_and] at q
      cases r <;> cases k : supplement x <;> cases g : ghan x.next <;>
        simp [routes,ok,k,g,h,Licensed,d,n,← q]
    · have a := (regular_iff x).mp h
      have no : supplement x = false := by
        rw [← Bool.not_eq_true,supplement_iff]
        simp [a]
      cases r <;> cases k : offer x false <;>
        simp [routes,ok,no,h,k,Licensed,d,a,← offer_iff]
  · have no := mt (inScope_iff x).mp d
    simp [routes,no,Licensed,d]

theorem routes_progress (x : Input) : Domain x ↔ ∃ r, Licensed x r := by
  refine ⟨fun d => ?_,fun ⟨_,h⟩ => h.1⟩
  simp only [← routes_iff,routes,inScope_iff,d,if_true]
  split
  · exact ⟨.received,by simp⟩
  · split
    · split <;> exact ⟨.regular,by simp⟩
    · exact ⟨.short,by simp⟩

structure Segment where
  left : Text
  vowel : Vowel
  long : Bool
  next : Next
  register : FirstMembers.Register

def send (x : Input) (r : Route) : Segment :=
  ⟨frontText x,x.final,r != .short,x.next,x.register⟩

def lengths : Pass Input Route Segment where
  accepts := Domain
  allows x r s := Licensed x r ∧ s = send x r
  run x := (routes x).map fun r => (r,send x r)
  checked := by
    intro x r s
    simp only [List.mem_map,routes_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨a,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl,rfl⟩
  progress := by intro x; simp [routes_progress]

/-! ## The phone that actually emerges is the next trigger -/

def register : FirstMembers.Register → SibilantLimits.Register
  | .ordinary => .ordinary
  | .rc => .rc
  | _ => .otherVedic

def sequence (s : Segment) (z : Sound) : SibilantLimits.Sequence :=
  let last := Retroflexion.Letter.simple (sound s.vowel s.long)
  { site := {before := [last],after := [Retroflexion.lit .u],
             out := [last,Retroflexion.lit z,Retroflexion.lit .u]}
    unit := if isSu s.next then .particleSu else .other
    register := register s.register }

def Sharp (s : Segment) :=
  s.register ≠ .ordinary ∧ s.vowel ≠ .a ∧ ∃ b, s.next = .sun b

def sharp (s : Segment) :=
  SibilantLimits.particleSu (sequence s .«ṣ»)

private theorem prior (v : Vowel) (b : Bool) :
    SibilantLimits.Prior [.simple (sound v b)] 0 ↔ v ≠ .a := by
  rw [← SibilantLimits.prior_iff]
  cases v <;> cases b <;> decide

private theorem vedic (r : FirstMembers.Register) :
    SibilantLimits.Vedic (register r) ↔ r ≠ .ordinary := by
  cases r <;> simp [register,SibilantLimits.Vedic]

private theorem su_iff (n : Next) : isSu n = true ↔ ∃ b, n = .sun b := by
  cases n <;> simp [isSu]

-- connects: Panini.Certified.FirstMembers | Panini.Certified.SibilantLimits | sharp_iff | The actual short or lengthened vowel occupies the final slot of the preceding pada before suñ.
theorem sharp_iff (s : Segment) : sharp s = true ↔ Sharp s := by
  rw [Sharp,← su_iff]
  simp [sharp,SibilantLimits.exactParticleSu.iff_spec,SibilantLimits.ParticleSuSpec,
    SibilantLimits.ConnectedVedic,Retroflexion.Input,Retroflexion.Result,sequence,
    prior,vedic,and_assoc]

/-- Why the dental is not a second branch. The general teacher option
grants it, but the narrower particle rule requires the retroflex. -/
theorem dental_blocked (s : Segment) (h : Sharp s) :
    SibilantLimits.priorWord (sequence s .s) = true ∧
    SibilantLimits.particleSu (sequence s .s) = false ∧ sharp s = true := by
  refine ⟨?_,?_,(sharp_iff s).mpr h⟩
  · simp [SibilantLimits.exactPriorWord.iff_spec,SibilantLimits.PriorWordSpec,
      Retroflexion.Input,Retroflexion.Both,Retroflexion.Result,sequence,prior,vedic,h.1,h.2.1]
  · rw [← Bool.not_eq_true,SibilantLimits.exactParticleSu.iff_spec]
    simp [SibilantLimits.ParticleSuSpec,Retroflexion.Result,sequence,Retroflexion.lit]

def pronoun (s : Segment) (retro : Bool) : ClusterChanges.Pronoun :=
  ⟨ClusterChanges.propose (ClusterChanges.lit (if retro then .«ṣ» else .s))
    [ClusterChanges.lit .u], s.register != .ordinary,false,
    if retro then "ṣu" else "su","asmad",if s.next == .sun true then "nas" else ""⟩

def nasal (s : Segment) (retro : Bool) := ClusterChanges.vedicNas (pronoun s retro)

private theorem nasal_iff (s : Segment) (z : Bool) :
    nasal s z = true ↔ z = true ∧ s.register ≠ .ordinary ∧ s.next = .sun true := by
  rw [nasal,ClusterChanges.exactNas.iff_spec]
  have p : ClusterChanges.Path (pronoun s true).w := by
    rw [← ClusterChanges.sound_iff]
    rfl
  cases z <;> simp [ClusterChanges.NasSpec,p,ClusterChanges.Changes,pronoun,
    ClusterChanges.propose,ClusterChanges.Unit.spell]
  exact fun _ _ => p

structure Edits where
  retroS : Bool
  retroN : Bool
  deriving DecidableEq

def edit (s : Segment) : Edits :=
  let z := sharp s
  ⟨z,nasal s z⟩

def EditsAt (s : Segment) (e : Edits) :=
  (e.retroS = true ↔ Sharp s) ∧ (e.retroN = true ↔ Sharp s ∧ s.next = .sun true)

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.ClusterChanges | edit_iff | Retroflex nas only when the prior suñ actually supplied ṣ through the intervening u.
theorem edit_iff (s : Segment) (e : Edits) : edit s = e ↔ EditsAt s e := by
  cases e with
  | mk z n =>
    simp only [edit,Edits.mk.injEq,EditsAt]
    rw [Bool.eq_iff_iff (a := sharp s) (b := z),Bool.eq_iff_iff (a := nasal s (sharp s)) (b := n),
      nasal_iff,sharp_iff]
    have eq : (Sharp s ∧ s.register ≠ .ordinary ∧ s.next = .sun true) ↔
        Sharp s ∧ s.next = .sun true :=
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1,h.2⟩⟩
    rw [eq]
    exact and_congr Iff.comm Iff.comm

def finish (s : Segment) (e : Edits) : Text :=
  s.left ++ [code s.vowel s.long] ++
    match s.next with
    | .sun b => [if e.retroS then 'z' else 's','u'] ++
        (if b then [if e.retroN then 'R' else 'n','a','s'] else [])
    | n => right n

def contact : Pass Segment Edits Text where
  accepts _ := True
  allows s e o := EditsAt s e ∧ o = finish s e
  run s := [(edit s,finish s (edit s))]
  checked := by
    intro s e o
    rw [List.mem_singleton,Prod.mk.injEq,← edit_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  progress := by
    intro s
    exact iff_of_true trivial ⟨edit s,_,(edit_iff _ _).mp rfl,rfl⟩

theorem feeds : lengths.Feeds contact := fun _ _ _ _ => trivial

def join := lengths.chain contact feeds

def Reading (x : Input) (r : Route) (e : Edits) (o : Text) :=
  Licensed x r ∧ EditsAt (send x r) e ∧ o = finish (send x r) e

-- connects: Panini.Certified.LengthConditions | Panini.Certified.ClusterChanges | exact_join | Resolve competing lengths, match any residual to its full citation and transport every licensed vowel through both later edits.
theorem exact_join (x : Input) (r : Route) (s : Segment) (e : Edits) (o : Text) :
    ((r,s,e),o) ∈ join.run x ↔ s = send x r ∧ Reading x r e o := by
  rw [join.checked]
  change ((Licensed x r ∧ s = send x r) ∧ EditsAt s e ∧ o = finish s e) ↔ _
  constructor
  · rintro ⟨⟨p,rfl⟩,q⟩
    exact ⟨rfl,p,q⟩
  · rintro ⟨rfl,p,q⟩
    exact ⟨⟨p,rfl⟩,q⟩

theorem surface_iff (x : Input) (o : Text) :
    o ∈ join.outputs x ↔ ∃ r e, Reading x r e o := by
  simp [Pass.outputs,List.mem_map,exact_join]

theorem progress (x : Input) :
    Domain x ↔ ∃ r e o, ((r,send x r,e),o) ∈ join.run x := by
  constructor
  · intro d
    obtain ⟨r,h⟩ := (routes_progress x).mp d
    exact ⟨r,lengths.continues contact feeds ((lengths.checked _ _ _).mpr ⟨h,rfl⟩)⟩
  · rintro ⟨r,e,o,h⟩
    exact ((exact_join ..).mp h).2.1.1

/-- Two acyclic passes. Both dependency and citation searches traverse
finite input lists. Each of at most two grades has one continuation. -/
theorem bound (x : Input) : (join.run x).length ≤ 2 := by
  have eq : (join.run x).length = (routes x).length := by
    simp [join,Pass.chain,lengths,contact,List.flatMap_map,Function.comp_def]
    generalize routes x = rs
    induction rs <;> simp_all [Nat.add_comm]
  rw [eq]
  unfold routes
  split
  · split
    · decide
    · split
      · split <;> decide
      · decide
  · decide

/-- A complete surface characterization for the mantra contact. The
result is independent of the number of matching citations, of any
simultaneous ṛc grant and of the action links on the initial word. -/
-- connects: Panini.Certified.FirstMembers | Panini.Certified.ClusterChanges | mantra_surface | For any connected i/u-final word before mantra suñ, only the lengthened spelling with ṣu and, if present, ṇas survives.
theorem mantra_surface (x : Input) (n : Bool) (edge : x.next = .sun n)
    (connected : x.connected = true) (reg : x.register = .rc ∨ x.register = .otherMantra)
    (ikFinal : x.final ≠ .a) :
    join.outputs x = [form x true ++ (if n then w "zuRas" else w "zu")] := by
  have m : Mantra x := ⟨connected,reg,ikFinal,n,edge⟩
  have a : Regular x := .inr (.inr (.inl m))
  have d : inScope x = true := by simp [inScope,connected,edge,ghan]
  have q : supplement x = false := by
    rw [← Bool.not_eq_true,supplement_iff]
    simp [a]
  have f : offer x false = false := by
    rw [← Bool.not_eq_true,offer_iff]
    simp [Ghan,edge]
  have one : routes x = [.regular] := by
    simp [routes,d,q,f,(regular_iff x).mpr a]
  have nr : x.register ≠ .ordinary := by
    rcases reg with h|h <;> simp [h]
  have z : sharp (send x .regular) = true :=
    (sharp_iff _).mpr ⟨nr,ikFinal,n,edge⟩
  have nz : nasal (send x .regular) true = n := by
    rw [Bool.eq_iff_iff,nasal_iff]
    simp [send,nr,edge]
  have ed : edit (send x .regular) = ⟨true,n⟩ := by simp [edit,z,nz]
  simp [join,Pass.outputs,Pass.chain,lengths,contact,one,ed]
  cases n <;> simp [finish,send,edge,form] <;> exact ⟨rfl,rfl⟩

private def wall : Input :=
  { front := [.p .p,.p .r], final := .a, next := .kara, related := [0], fabricated := true }

private def shineSite : Input :=
  {front := [.p .n],final := .i,next := .kasa true,related := [0]}

private def hymn : Input :=
  {front := [.p .a,.p .bh],final := .i,next := .sun true,register := .rc}

private def hair : Input :=
  {front := [.p .k,.p .e,.p .«ś»],final := .a,next := .kesi,
    construction := 7,citations := [(7,w "keSAkeSi")]}

theorem prefix_controls :
    join.outputs wall = [w "prAkAra"] ∧
    join.outputs {wall with fabricated := false} = [w "prakAra"] ∧
    join.outputs {wall with human := true} = [w "prakAra"] ∧
    join.outputs {wall with front := [.p .p,.p .r,.p .a,.p .t], final := .i,next := .vesa} = [w "pratIveSa",w "prativeSa"] ∧
    join.outputs shineSite = [w "nIkASa"] ∧
    join.outputs {shineSite with related := [1]} = [w "nikASa"] ∧
    join.outputs {shineSite with next := .kasa false} = [w "nikASa"] ∧
    join.outputs {wall with next := .kasa true} = [w "prakASa"] := by decide

theorem verse_controls :
    mantra hymn = true ∧ verse hymn = true ∧
    join.outputs hymn = [w "aBIzuRas"] ∧
    join.outputs {hymn with register := .otherMantra} = [w "aBIzuRas"] ∧
    join.outputs {hymn with register := .vedicProse} = [w "aBizuRas"] ∧
    join.outputs {hymn with register := .ordinary} = [w "aBisunas"] ∧
    join.outputs {hymn with next := .sun false} = [w "aBIzu"] ∧
    join.outputs {hymn with connected := false} = [] := by decide

theorem citation_controls :
    routes hair = [.received] ∧ join.outputs hair = [w "keSAkeSi"] ∧
    join.outputs {hair with construction := 8} = [w "keSakeSi"] ∧
    join.outputs {hair with next := .kaci} = [w "keSakaci"] ∧
    join.outputs {hair with before := ['a']} = [w "keSakeSi"] ∧
    supplement {hymn with citations := [(0,w "aBIsunas")]} = false ∧
    routes {hymn with citations := [(0,w "aBIsunas")]} = [.regular] := by decide

end Panini.Whole.LengthJoin
