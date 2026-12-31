import Panini.Derivation.CompoundEdit
import Panini.Whole.PrefixTone
import Panini.Whole.Arguments
import Panini.Whole.FinalLoss
import Panini.Whole.ObliqueGrade
import Panini.Certified.VerbScopes
import Panini.Certified.PronounScope
import Panini.Certified.StemElisions
import Panini.Certified.FirstMembers
import Panini.Certified.ConsonantChoice

/-!
# Two sources of ī and a dative that keeps neither

Masculine directional añc with adjacent sam or ud, ordinary non-worship
sense. The moving party is also the referent of an outer recipient
expression. Take analysed occurrences, directed semantic dependencies,
finiteness, participant identity, the outer technical role and any prior
expressions, and ordinary cardinal number as input. This is the plain
recipient construction. No special case competitor, lexical ambiguity,
accent, optional consonant doubling or external sandhi. The examples
check forms, without attributing this particular recipient context to
the commentators.

CompoundEdit already treats nominative dual, accusative plural and
instrumental singular with an assumed nominal companion. Reuse its
marker and root calculation. Here an attached prādi in the conventional
upapada use supplies the prior of 3.2.59 as in Certified.VerbScopes.
The lexical analysis includes that underlying subanta use, excluding
an isolated prefix label. Check its event link and the obligatory
nonfinite pair. TurnTone starts after nasal loss and takes other
preverbs to strong su. Here *all three* endings are outside suṬ. The
live distinction is bha versus pada, including c → k → g before bh.

Kāśikā and accompanying commentaries, following the project numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
  añc with an upapada, including udaṅ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
  prādi in verbal use and the connected tatpuruṣa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.13.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
  Unexpressed recipient and the dative triplet.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.4.htm
  Initial ṅ disappears. Final m and s of inflectional endings survive.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
  Vowel onset after marker removal gives bha in place of pada.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.138.htm
  Nyāsa traces the n-less ac to kvin and 6.4.24.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.139.htm
  Kāśikā cites udīce. Tattvabodhinī calls ī the exception to deletion
  and cites udagbhyām where bha fails.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.93.htm
  Laghu gives samyagbhyām. Bālamanoramā explains samīcaḥ by a-loss
  then lengthening. The dative samīce and both plurals are predictions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.138.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
  Nyāsa on the order of lengthening and glide formation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.62.htm
  For c follow the earlier general ku, as in Laghu on 62, then jaś.
  The plural s passes through ru to visarga as in FinalLoss.
-/

namespace Panini.Whole.SelfLoss
open Batch Certified Derivation Integration
open B063 (Count)
open B126 (Phone Form)
open CaseAssignment (Argument Unexpressed)

inductive Bearing where
  | sam | ud
  deriving DecidableEq, Repr

def key : Bearing → String
  | .sam => "sam" | .ud => "ud"

structure Input where
  bearing : Bearing
  prior : Nat
  event : Nat
  links : List (Nat × Nat)
  finite : List Nat := []
  actor : Nat
  outer : Argument
  count : Nat

def Linked (x : Input) :=
  (x.prior,x.event) ∈ x.links ∧ x.prior ≠ x.event ∧
  x.prior ∉ x.finite ∧ x.event ∉ x.finite ∧ x.outer.target.nominal = x.actor

def Eligible (x : Input) :=
  Linked x ∧ Unexpressed x.outer ∧ x.outer.target.role = .recipient

def Domain (x : Input) := Eligible x ∧ 0 < x.count

def token (x : Input) : Stack.Token :=
  {word := key x.bearing,
   related := (x.links.filter fun e => e.1 == x.prior).map Prod.snd}

def verbal (x : Input) := Stack.marked ⟨x.event,.other "añc",true⟩ (token x)

theorem verbal_iff (x : Input) : verbal x = true ↔ (x.prior,x.event) ∈ x.links := by
  have ok : Stack.Member (token x) :=
    ⟨by change key x.bearing ∈ B015.pradi; cases x.bearing <;> decide,rfl⟩
  rw [verbal,Stack.marked_iff,and_iff_right ok]
  simp [token,List.mem_map,Prod.exists]

def compound (x : Input) : Coordination.Particle :=
  {context :=
    ⟨⟨⟨x.prior,key x.bearing,none⟩,⟨x.event,"añc",none⟩,x.links⟩,x.finite⟩
   gati := if verbal x then [x.prior] else []
   pradi := B015.pradi, karmapravacaniya := [], indeclinables := []}

def offer (x : Input) : VerbScopes.Kvin :=
  let p := if verbal x then VerbScopes.Prior.preverb (key x.bearing) else .alone
  let sense := if x.outer.target.nominal = x.actor then Absolutives.Denoted.agent else .other
  ⟨.anc,p,sense,"kvin",.attach p .anc false⟩

def form (x : Input) :=
  VerbScopes.kvin (offer x) &&
    Coordination.particleRun ⟨compound x,.join .tatpurusa [x.prior,x.event]⟩

-- connects: Panini.Whole.PrefixStack | Panini.Certified.VerbScopes | form_iff | A reverse dependency alone can connect the pair but cannot supply the attached preverb for the agentive kvin.
-- connects: Panini.Certified.Coordination | Panini.Certified.VerbScopes | form_iff | The nonfinite tatpuruṣa and the kṛt grant must refer to the same linked action.
theorem form_iff (x : Input) : form x = true ↔ Linked x := by
  rw [form,Bool.and_eq_true,VerbScopes.exactKvin.iff_spec,
    Coordination.exactParticles.iff_spec]
  by_cases h : (x.prior,x.event) ∈ x.links
  · have v := (verbal_iff x).mpr h
    by_cases a : x.outer.target.nominal = x.actor <;>
      simp [VerbScopes.KvinSpec,offer,v,a,Coordination.particleSpec,
        Coordination.Compatible,Coordination.Pair.ids,compound,h,Linked,and_assoc]
  · have v := Bool.eq_false_iff.mpr (mt (verbal_iff x).mp h)
    simp [VerbScopes.KvinSpec,offer,v,Linked,h]

/-- The unaccented body of directional añc after the licensed silent kṛt. -/
def body := ((CompoundEdit.roots false).headD "").toList

theorem body_eq : body = ['a','c'] := by
  rw [body,CompoundEdit.kvin.2.2.1]
  rfl

def citation (n : Count) := Nominal.notationOf (Nominal.recorded .dat n)

def admit (x : Input) (n : Count) :=
  let w := key x.bearing ++ String.mk body
  form x && Arguments.ordinary (Cases.canonical x.outer n .dat) &&
    Nominal.acceptsNumber .dat x.count n &&
    Feminines.inflect ⟨.stem,w,.dat,n,w,citation n⟩

theorem recipient (a : Argument) (n : Count) :
    Arguments.ordinary (Cases.canonical a n .dat) = true ↔
    Unexpressed a ∧ a.target.role = .recipient := by
  rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
  cases e : a.target.role <;> simp [Cases.canonical,e,Arguments.row]

-- connects: Panini.Whole.Arguments | Panini.Whole.Attachment | admit_iff | Resolve prior expression before assigning a numbered recipient ending on the same bearer of the directional compound.
theorem admit_iff (x : Input) (n : Count) :
    admit x n = true ↔ Eligible x ∧ Nominal.Numbered x.count n := by
  simp [admit,form_iff,recipient,Nominal.number_iff,citation,(Nominal.recitations .dat n).2.1,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal,Eligible,and_assoc]

abbrev Cell := Bearing × Count

def select (x : Input) :=
  ((NumberCase.number? x.count).filter (admit x)).toList.map fun n =>
    (n,(x.bearing,n))

def Selected (x : Input) (n : Count) (c : Cell) :=
  (Eligible x ∧ Nominal.Numbered x.count n) ∧ c = (x.bearing,n)

theorem select_iff (x : Input) (n : Count) (c : Cell) :
    (n,c) ∈ select x ↔ Selected x n c := by
  simp [select,Option.mem_def,Option.filter_eq_some,Nominal.column,admit_iff,
    Selected,eq_comm (a := c),and_assoc,and_left_comm,and_comm]

def initial : Pass Input Count Cell where
  accepts := Domain
  allows := Selected
  run := select
  checked := select_iff
  progress x := by
    constructor
    · rintro ⟨h,k⟩
      cases g : NumberCase.number? x.count with
      | none => exact (Nat.ne_of_gt k ((NumberCase.count_iff _).1.mp g)).elim
      | some n => exact ⟨n,_,⟨h,(Nominal.column ..).mp g⟩,rfl⟩
    · rintro ⟨n,_,⟨h,k⟩,_⟩
      refine ⟨h,?_⟩
      cases n <;> simp only [Nominal.Numbered] at k <;> omega

/-! The same marker log supplies the suffix onset, marker history and
the audible string. Each mapping below is checked on the entire triplet. -/

def teaching : String → List B008.Phone
  | "bhyām" => [.c (.stop .labial .voicedAsp),.c .y,B008.oral .aa,.c (.stop .labial .nasal)]
  | "bhyas" => [.c (.stop .labial .voicedAsp),.c .y,B008.oral .a,.c .s]
  | s => ObliqueGrade.recite s

def phone : B008.Phone → Option Phone
  | .c (.stop .velar .nasal) => some (.p .«ṅ»)
  | .c (.stop .labial .voicedAsp) => some (.p .bh)
  | .c (.stop .labial .nasal) => some (.p .m)
  | .c .y => some (.p .y)
  | .v .aa _ false => some .aa
  | .v .e _ false => some (.p .e)
  | v => FinalLoss.project v

def log (n : Count) := Markers.parse Address.domain (teaching (citation n))
def audible (n : Count) := (Markers.audible (log n)).filterMap phone
def marks (n : Count) := (Markers.deleted (log n)).filterMap phone

def heard : Count → Form
  | .sg => [.p .e]
  | .du => [.p .bh,.p .y,.aa,.p .m]
  | .pl => [.p .bh,.p .y,.p .a,.p .s]

def tail : Count → String
  | .sg => "e" | .du => "bhyām" | .pl => "bhyas"

-- connects: Panini.Derivation.Markers | Panini.Whole.Attachment | alignment | Only singular loses a velar marker while protected m and s survive the two initial bh clusters.
theorem alignment (n : Count) :
    Markers.spell (Markers.source (log n)) = B063.sup .dat n ∧
    audible n = heard n ∧ marks n = (if n = .sg then [.p .«ṅ»] else []) ∧
    FinalLoss.text (audible n) = tail n := by
  unfold audible marks log citation
  rw [(Markers.accounting ..).1,(Markers.accounting ..).2.1,(Nominal.recitations .dat n).2.1]
  cases n <;> exact ⟨rfl,rfl,rfl,rfl⟩

def strong (n : Count) :=
  PronounScope.endingRule .ordinary
    ⟨.masculine,.sup ⟨.dative,match n with
      | .sg => .singular | .du => .dual | .pl => .plural⟩⟩

theorem no_strong (n : Count) : strong n = false := by
  simp [← Bool.not_eq_true,strong,PronounScope.exactSut.iff_spec,PronounScope.sutSpec]

def suffix (n : Count) : Bases.Suffix :=
  {family := .sup (Nominal.cellIndex .dat n)
   onset := ((audible n).headD (.p .h)).radical
   markers := (marks n).map Phone.radical
   sarvanamasthana := strong n}

def edge (c : Cell) (t : Bases.Title) : Bases.Edge :=
  let l := if c.1 = .sam then [Sound.s,.a,.m] else [.u,.d]
  ⟨l ++ [.a,.c],some (suffix c.2),t⟩

def weak (c : Cell) := Bases.classify Bases.bha (edge c .bha)
def pada (c : Cell) := !weak c && Bases.classify Bases.svadi (edge c .pada)

-- connects: Panini.Certified.PronounScope | Panini.Certified.Bases | boundary | Outside suṬ throughout the triplet, the surviving e alone displaces pada.
theorem boundary (c : Cell) :
    (weak c = true ↔ c.2 = .sg) ∧ (pada c = true ↔ c.2 ≠ .sg) := by
  have regular : Bases.normal (suffix c.2) := ⟨.inl ⟨_,rfl⟩,no_strong c.2⟩
  have w : weak c = true ↔ c.2 = .sg := by
    simp [weak,Bases.exactBha.iff_spec,Bases.bhaSpec,edge,regular]
    rw [suffix,(alignment c.2).2.1,(alignment c.2).2.2.1]
    cases c.2 <;> decide
  exact ⟨w,by simp [pada,← Bool.not_eq_true,w,Bases.exactSvadi.iff_spec,
    Bases.svadiSpec,edge,regular]⟩

/-! Competing proposals on the very same n-less body. The lexical prior
is recorded before the first member's sound changes. -/

def slp (s : Form) := (s.map Grammar.Phonemes.from126).map Strong.slp

def trial (c : Cell) (r : List Char) : StemElisions.Bha :=
  {prior := (key c.1).toList, part := .anc, body := body, bha := weak c
   following := {sounds := slp (audible c.2),marks := slp (marks c.2),series := .nominal}
   out := (key c.1).toList ++ r}

def dropA (c : Cell) := StemElisions.acDrop (trial c ['c'])
def replaceA (c : Cell) :=
  StemElisions.upward ⟨trial c ['I','c'],some (key c.1).toList⟩

-- connects: Panini.Derivation.CompoundEdit | Panini.Certified.StemElisions | competition | Nasal loss under silent kvin exposes a deletion proposal even for ud, where ī competes in the same singular cell.
theorem competition (c : Cell) :
    (dropA c = true ↔ c.2 = .sg) ∧
    (replaceA c = true ↔ c.1 = .ud ∧ c.2 = .sg) := by
  have u : (key c.1).data = ['u','d'] ↔ c.1 = .ud := by cases c.1 <;> decide
  simp [dropA,replaceA,StemElisions.exactAcDrop.iff_spec,StemElisions.AcDrop,
    StemElisions.exactUpward.iff_spec,StemElisions.Upward,trial,u,body_eq,(boundary c).1]

def residue (c : Cell) :=
  if replaceA c then ['I','c'] else if dropA c then ['c'] else body

theorem priority (c : Cell) : residue c =
    if c.2 = .sg then (if c.1 = .ud then ['I','c'] else ['c']) else ['a','c'] := by
  by_cases a : c.2 = .sg <;>
    simp [residue,(competition c).1,(competition c).2,a,body_eq]

theorem survives (c : Cell) : (residue c).getLast? = some 'c' := by
  rw [priority]
  split <;> first | rfl | split <;> rfl

/-- The underlying suffix is silent by its type. A surviving a can
still condition yaṇ. The order is critical when a has disappeared. -/
def expand (b : Bearing) (r : List Char) :=
  FirstMembers.form "sam" FirstMembers.direction "sami" false
    ⟨{left := key b,right := "añc",suffix := "kvin",
      intrinsicallyZero := CompoundEdit.silentKit,lostA := r == ['c']},"sami"⟩

theorem expand_iff (b : Bearing) (r : List Char) :
    expand b r = true ↔ b = .sam := by
  rw [expand,FirstMembers.exactSami.iff_spec]
  cases b <;> simp [FirstMembers.Sami,FirstMembers.Takes,FirstMembers.Direction,
    FirstMembers.Inside,CompoundEdit.kvin.2.1,key]

def stretch (r : List Char) :=
  FirstMembers.lengthen FirstMembers.residual
    ⟨{key := "sami",front := [.p .s,.p .a,.p .m],last := .p .i,following := .member "añc",
      lostN := !body.contains 'n',lostA := r == ['c'],
      initial := (r.head?.bind Grammar.Phonemes.readChar?).map Grammar.Phonemes.to126},
     [.p .s,.p .a,.p .m,.ii]⟩

theorem stretch_iff (r : List Char) : stretch r = true ↔ r = ['c'] := by
  rw [stretch,FirstMembers.exactResidual.iff_spec]
  constructor
  · exact fun h => beq_iff_eq.mp h.2.2.2.1
  · rintro rfl
    refine ⟨⟨rfl,.ii,rfl,.inr (.inl ⟨.inl rfl,rfl⟩)⟩,rfl,?_,rfl,?_,.inr (.inl rfl)⟩
    · rw [body_eq]
      rfl
    · have k := (Grammar.Phonemes.readChar_iff 'c' (.listed .c)).mpr rfl
      simp only [List.head?_cons,Option.bind_some,k]
      rfl

def seam (b : Bearing) (r : List Char) :=
  let l := if expand b r then "sami" else key b
  if l == "sami" && stretch r then "samī"
  else if Sandhi.beforeVowel Sandhi.yan (PrefixTone.contact l (String.mk r)) then
    String.mk (l.toList.dropLast ++ ['y'])
  else l

theorem glide (l : String) (r : List Char) :
    Sandhi.beforeVowel Sandhi.yan (PrefixTone.contact l (String.mk r)) = true ↔
    l.toList.getLast? = some 'i' ∧ r.head? = some 'a' := by
  rw [Sandhi.exactGlide.iff_spec]
  have m : Sandhi.MapsTo (PrefixTone.contact l (String.mk r)) Sandhi.yanRows :=
    ⟨.i,[Sandhi.basic .y],rfl,List.mem_cons_self,rfl⟩
  have a : Sandhi.Ac (PrefixTone.contact l (String.mk r)).y := .inl List.mem_cons_self
  rw [Sandhi.BeforeVowel,and_iff_left ⟨a,m⟩]
  simp [PrefixTone.contact,String.toList]

-- connects: Panini.Certified.StemElisions | Panini.Certified.FirstMembers | join_eq | The actual reduction of ac to c triggers lengthening on the substituted sami. The exception after ud never reaches that site.
-- connects: Panini.Certified.FirstMembers | Panini.Certified.Sandhi | join_eq | Before a bh-initial ending, retained a lets the i of sami glide rather than lengthen.
theorem join_eq (c : Cell) :
    seam c.1 (residue c) =
      if c.1 = .sam then (if c.2 = .sg then "samī" else "samy") else "ud" := by
  simp only [seam,expand_iff,Bool.and_eq_true,beq_iff_eq,stretch_iff,glide,priority]
  rcases c with ⟨b,n⟩
  cases b <;> cases n <;> decide

/-! The designation from the nominal pass also decides jaś at the
pre-affix edge. Check ku independently, since a jhal can trigger it
even without final position. -/

def window (c : Cell) (x z : Sound) : ConsonantChoice.Contact :=
  {x, right := (audible c.2).map Phone.radical,padaEnd := pada c,
   root := some "añc",affixes := ["kvin"],out := z}

theorem velar_iff (c : Cell) :
    ConsonantChoice.cu (window c .c .k) = true ↔ c.2 ≠ .sg := by
  rw [ConsonantChoice.exactCu.iff_spec,ConsonantChoice.CuSpec]
  have k : ConsonantChoice.ToVelar (window c .c .k).x (window c .c .k).out :=
    (ConsonantChoice.velarize_iff ..).mp rfl
  rw [and_iff_left k,ConsonantChoice.ContactSpec]
  simp only [window,(boundary c).2,(alignment c.2).2.1]
  cases c.2 <;> simp [heard,Phone.radical,ConsonantChoice.Jhal]

def stop (c : Cell) (r : List Char) : Sound :=
  let last := (r.getLast?.bind Grammar.Phonemes.readSound?).getD .h
  let mid := if ConsonantChoice.cu (window c last .k) then Sound.k else last
  if ConsonantChoice.finalVoiced (window c mid .g) then .g else mid

-- connects: Panini.Certified.Bases | Panini.Certified.ConsonantChoice | stop_eq | In the singular the palatal survives both tests. The bh-initial endings expose the same c as pada-final and the resulting k takes jaś.
theorem stop_eq (c : Cell) :
    stop c (residue c) = if c.2 = .sg then Sound.c else .g := by
  have k : Grammar.Phonemes.readSound? 'c' = some .c :=
    (Grammar.Phonemes.readSound_iff ..).mpr rfl
  have voice (x : Sound) :
      ConsonantChoice.finalVoiced (window c x .g) = true ↔
      c.2 ≠ .sg ∧ ConsonantChoice.Voice x .g := by
    rw [ConsonantChoice.exactFinalVoiced.iff_spec]
    exact and_congr (boundary c).2 Iff.rfl
  have v : ConsonantChoice.Voice .k .g := .inl ⟨List.mem_cons_self,rfl⟩
  by_cases h : c.2 = .sg <;> simp [stop,survives,k,velar_iff,voice,h,v]

structure Trace where
  right : List Char
  left : String
  finalStop : Sound
  ending : String
  deriving DecidableEq

def record (c : Cell) : Trace :=
  let r := residue c
  ⟨r,seam c.1 r,stop c r,FinalLoss.text (audible c.2)⟩

def visible (t : Trace) :=
  t.left ++ CompoundEdit.iast (String.mk t.right.dropLast) ++
    Nasal.iast (.listed t.finalStop) ++ t.ending

/-- A segmental relation independent of the tests. The two singular
histories put their long vowel on opposite sides of the member cut. -/
def Changes (c : Cell) (t : Trace) :=
  t.ending = tail c.2 ∧
    ((c.2 = .sg ∧ t.finalStop = .c ∧
       ((c.1 = .sam ∧ t.left = "samī" ∧ t.right = ['c']) ∨
        (c.1 = .ud ∧ t.left = "ud" ∧ t.right = ['I','c']))) ∨
     (c.2 ≠ .sg ∧ t.finalStop = .g ∧ t.right = ['a','c'] ∧
       ((c.1 = .sam ∧ t.left = "samy") ∨ (c.1 = .ud ∧ t.left = "ud"))))

theorem record_eq (c : Cell) :
    record c =
      ⟨if c.2 = .sg then (if c.1 = .ud then ['I','c'] else ['c']) else ['a','c'],
       if c.1 = .sam then (if c.2 = .sg then "samī" else "samy") else "ud",
       if c.2 = .sg then .c else .g,tail c.2⟩ := by
  simp only [record,join_eq,stop_eq,(alignment c.2).2.2.2]
  rw [priority]

theorem changes_iff (c : Cell) (t : Trace) : Changes c t ↔ record c = t := by
  rw [record_eq]
  rcases c with ⟨b,n⟩
  rcases t with ⟨r,l,z,e⟩
  cases b <;> cases n <;>
    simp [Changes,eq_comm,and_assoc,and_left_comm,and_comm]

def Realized (c : Cell) (t : Trace) (w : String) :=
  Changes c t ∧ FinalLoss.Paused (visible t) w

def finish : Pass Cell Trace String where
  accepts _ := True
  allows := Realized
  run c := [(record c, FinalLoss.pause (visible (record c)))]
  checked c t w := by
    simp only [List.mem_singleton,Prod.mk.injEq,Realized,changes_iff,FinalLoss.pause_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  progress c := iff_of_true trivial
    ⟨_,_,(changes_iff c _).mpr rfl,(FinalLoss.pause_iff _ _).mpr rfl⟩

theorem feeds : initial.Feeds finish := fun _ _ _ _ => trivial
def grammar := initial.chain finish feeds
def words := grammar.outputs

def Evidence (x : Input) (w : String) :=
  Eligible x ∧ ∃ n t, Nominal.Numbered x.count n ∧ Realized (x.bearing,n) t w

-- connects: Panini.Whole.Arguments | Panini.Certified.StemElisions | complete | A numbered, unexpressed outer recipient selects precisely the live environments for a-loss and its ud exception.
-- connects: Panini.Certified.ConsonantChoice | Panini.Whole.FinalLoss | complete | The changed stem-final stop precedes the actual suffix, whose retained plural s alone reaches the visarga derivation.
theorem complete (x : Input) (w : String) : w ∈ words x ↔ Evidence x w := by
  rw [words,Pass.realizes]
  constructor
  · rintro ⟨⟨n,c,t⟩,⟨⟨h,k⟩,e⟩,u⟩
    change c = (x.bearing,n) at e
    subst c
    exact ⟨h,n,t,k,u⟩
  · rintro ⟨h,n,t,k,u⟩
    exact ⟨(n,(x.bearing,n),t),⟨⟨h,k⟩,rfl⟩,u⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ words x := by
  simp only [words,Pass.realizes]
  rw [exists_comm]
  exact grammar.progress x

theorem continues {x : Input} {n : Count} {c : Cell} (h : (n,c) ∈ initial.run x) :
    ∃ t w, ((n,c,t),w) ∈ grammar.run x :=
  Pass.continues initial finish feeds h

/-- Acyclic composition. Both passes are total on finite lists and
neither branches. No depth parameter or unproved search bound. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  simp only [grammar,Pass.chain,initial,select]
  cases (NumberCase.number? x.count).filter (admit x) <;> simp [finish]

/-- An inverse on successful outputs only. Distinct spelling at pause
recovers both the member and the count class, even though both singular
forms have -īce. -/
def readBack (w : String) : Cell :=
  (if w.toList.head? = some 's' then .sam else .ud,
   if w.toList.getLast? = some 'e' then .sg
   else if w.toList.getLast? = some 'm' then .du else .pl)

theorem observed {c : Cell} {t : Trace} {w : String} (h : Realized c t w) :
    readBack w = c ∧ (w.toList.contains 'g' = true ↔ c.2 ≠ .sg) ∧
      (w.toList.contains 'ī' = true ↔ c.2 = .sg) := by
  rw [(FinalLoss.pause_iff _ _).mp h.2,← (changes_iff c t).mp h.1,record_eq]
  rcases c with ⟨b,n⟩
  cases b <;> cases n <;> decide

theorem recover {x : Input} {w : String} (h : w ∈ words x) :
    (readBack w).1 = x.bearing ∧ Nominal.Numbered x.count (readBack w).2 ∧
    (w.toList.contains 'g' = true ↔ 2 ≤ x.count) ∧
    (w.toList.contains 'ī' = true ↔ x.count = 1) := by
  obtain ⟨_,n,t,k,u⟩ := (complete x w).mp h
  obtain ⟨a,b,d⟩ := observed u
  rw [a,b,d]
  refine ⟨rfl,k,?_,?_⟩ <;> cases n <;> simp [Nominal.Numbered] at k ⊢ <;> omega

def sample (b : Bearing) (k : Nat) : Input :=
  {bearing := b,prior := 2,event := 5,links := [(2,5)],actor := 7,
   outer := ⟨⟨11,7,.recipient⟩,[]⟩,count := k}

theorem cited :
    words (sample .ud 1) = ["udīce"] ∧
    words (sample .ud 2) = ["udagbhyām"] ∧
    words (sample .sam 2) = ["samyagbhyām"] := by decide

theorem predictions :
    words (sample .sam 1) = ["samīce"] ∧
    words (sample .ud 3) = ["udagbhyaḥ"] ∧
    words (sample .sam 8) = ["samyagbhyaḥ"] := by decide

theorem controls :
    words {sample .ud 1 with links := [(5,2)]} = [] ∧
    words {sample .sam 1 with finite := [5]} = [] ∧
    words {sample .ud 2 with actor := 8} = [] ∧
    words {sample .ud 2 with outer := ⟨⟨11,7,.instrument⟩,[]⟩} = [] ∧
    words {sample .sam 2 with outer :=
      ⟨⟨11,7,.recipient⟩,[⟨⟨11,7,.recipient⟩,some .krt⟩]⟩} = [] ∧
    words (sample .sam 0) = [] ∧
    "udce" ∉ words (sample .ud 1) ∧ "samyace" ∉ words (sample .sam 1) ∧
    "udīcbhyām" ∉ words (sample .ud 2) ∧ "samyakbhyām" ∉ words (sample .sam 2) := by
  rw [cited.1,predictions.1,cited.2.1,cited.2.2]
  decide

end Panini.Whole.SelfLoss
