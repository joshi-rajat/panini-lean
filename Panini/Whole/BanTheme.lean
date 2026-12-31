import Panini.Whole.StrideVoice
import Panini.Whole.DivStem
import Panini.Whole.NayaSign
import Panini.Certified.ClassMarkers
import Panini.Certified.StemChanges
import Panini.Certified.EndingChanges

/-!
# When can a passive and a self-acting subject have the same plural verb?

The third plural is new here. VerbalDomains.agent_words has singular
examples and an aorist. Its matched event is replaced here by a search
among prior analyses with lexical, role, process and bearer identity.
DivStem and TanStem assume parasmaipada and use different roots.
StrideVoice supplies the three marker logs but excludes karmakartṛ.

Kāśikā and Nyāsa on 3.1.87 require the same root and an object-located
event. For 89 take nam of bending a stick with implicit causation in the
comparison, not an agent bowing. The prohibition withdraws only inherited
yak. It leaves the middle, and leaves ordinary passive yak intact.
On 90 take kuṣ in extraction and rañj in dyeing. The eastern replacement
couples śyan with parasmaipada and requires the two transferred proposals.
The commentaries give singular namate, kuṣyati/kuṣyate, rajyati/rajyate.
The plurals below are predictions, not citations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm

On rañj the Nyāsa at 90 explicitly invokes 6.4.24. The input of that
operation has dental n before palatal assimilation. The middle jh is
tested after the class sign, as in the cyavante / plavante discussion
at 7.1.5. Internal short a yields to the new a at this junction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm

Only ordinary unprefixed present laṭ on the affected participant, one
intended object at most and one possible associate. Self-action has no
separate object. Lexical readings, process labels and participant
identities are analysed input. No reflexive, other active use, bhāva,
supplements to 89, other tenses, accent or external sandhi. The endpoint
is internal SLP1 (z for ṣ) with no optional doubling. Failure is local
to this contrast.
-/

namespace Panini.Whole.BanTheme
open Batch Grammar Certified Derivation
open StrideVoice (Sign)
open ClassMarkers (Host Predication Reading Proposal Effect Site Source)
open B018 (Pada)

inductive Root where
  | bend | extract | dye
  deriving DecidableEq

def key : Root → String
  | .bend => "nam.bend" | .extract => "kuṣ.extract" | .dye => "rañj.dye"

def host (r : Root) : Host := ⟨key r,[]⟩

structure Request where
  root : Root
  time : Tense.Calendar
  party : Personal.Party
  actor : Nat
  bearer : Nat
  process : String
  prior : List (String × Reading)
  object : Option Nat := none
  associate : Option B018.Associate := none
  current : Option PastStems.Marker := none

def denotation (x : Request) : Absolutives.Assignment :=
  {affix := .lakara .lat, result := if x.actor = x.party.id then .agent else .object,
   valency := if x.object = some x.party.id then .objectIntended else .intransitive}

def event (x : Request) : Predication :=
  {current := ⟨x.party.id,if x.actor = x.party.id then .agent else .object,x.process,x.bearer⟩,
   finiteL := Absolutives.finite (denotation x), comparisons := x.prior}

theorem finite_iff (x : Request) :
    (event x).finiteL = true ↔ x.actor = x.party.id ∨ x.object = some x.party.id := by
  change Absolutives.finite (denotation x) = true ↔ _
  rw [Absolutives.exactFinite.iff_spec]
  by_cases a : x.actor = x.party.id <;> by_cases b : x.object = some x.party.id <;>
    simp [Absolutives.FiniteSpec,Absolutives.Passive,denotation,a,b]

def Prior (x : Request) :=
  (key x.root,⟨x.party.id,ClassMarkers.Role.object,x.process,x.bearer⟩) ∈ x.prior

def loan (x : Request) (e : Effect) : ClassMarkers.Query Predication ClassMarkers.Transfer :=
  ⟨host x.root,event x,host x.root,x.party.id,.agent,e⟩

def borrow (x : Request) (e : Effect) := ClassMarkers.run ClassMarkers.objectLike (loan x e)

-- connects: Panini.Certified.Absolutives | Panini.Certified.ClassMarkers | borrow_iff | The actual finite role is tested before comparing the process with an object having the same bearer.
theorem borrow_iff (x : Request) (e : Effect) (he : e = .yak ∨ e = .middle) :
    borrow x e = true ↔ x.actor = x.party.id ∧ x.party.id = x.bearer ∧ Prior x := by
  rw [borrow,ClassMarkers.exactObjectLike.iff_spec]
  simp only [ClassMarkers.ObjectLike,← ClassMarkers.compare_iff,loan,finite_iff]
  rcases he with rfl | rfl <;> by_cases h : x.actor = x.party.id <;>
    simp [ClassMarkers.same,ClassMarkers.answer,ClassMarkers.TransferOf,event,host,Prior,h]

def Context (x : Request) :=
  Tense.Present x.time ∧ Personal.controller x.party x.associate = some Markers.thirdPlural ∧
  x.party.id = x.bearer ∧
    ((x.actor = x.party.id ∧ x.object = none ∧ Prior x) ∨
     (x.actor ≠ x.party.id ∧ x.object = some x.party.id))

def admit (x : Request) :=
  Tense.ongoing {time := x.time,result := .give .lat} &&
  decide (Personal.controller x.party x.associate = some Markers.thirdPlural) &&
  decide (x.party.id = x.bearer) &&
  (if x.actor = x.party.id then x.object.isNone && borrow x .yak && borrow x .middle
   else (event x).finiteL)

theorem admit_iff (x : Request) : admit x = true ↔ Context x := by
  by_cases a : x.actor = x.party.id <;> by_cases b : x.party.id = x.bearer <;>
    simp [admit,Context,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
      borrow_iff x .yak (.inl rfl),borrow_iff x .middle (.inr rfl),finite_iff,a,b,and_assoc]
  have n : x.actor ≠ x.bearer := fun e => a (e.trans b.symm)
  simp [n]

def Domain (x : Request) := Context x ∧ x.current = none

/-! ## Actual proposals before the two interventions

Probe the unmodified middle jha. The eastern replacement will change
both the sign and the choice of personal ending. -/

def source (x : Request) : Source :=
  if x.actor = x.party.id then .analogy else .passive

def role (x : Request) : ItMarkers.RoleSelection :=
  ⟨if x.actor = x.party.id then .karmakartari else .karman,
   .finite (Personal.grantSlot Markers.thirdPlural),.tang .jha⟩

def designation : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,⟨.atmane,.third,.pl⟩),
   markers := [], out := [.sarvadhatuka]}

def frame (x : Request) : PastStems.Input :=
  {root := .lex (key x.root), current := x.current,
   gana := match x.root with | .bend => .bhu | .extract => .kri | .dye => .div,
   next := .other (Agreement.make .atmane .prathama .bahu).citation,
   sarva := Absolutives.assigns designation .sarvadhatuka,
   meaning := if x.actor = x.party.id then .objectAgent else .object}

def available (x : Request) :=
  admit x && ItMarkers.nonAgent (role x) &&
    PastStems.run PastStems.yak (PastStems.trial (frame x) .yak)

theorem sarva : Absolutives.assigns designation .sarvadhatuka = true :=
  (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

-- connects: Panini.Certified.ItMarkers | Panini.Certified.PastStems | available_iff | Either genuine or transferred object treatment offers middle jha, but it takes a vacant slot before that ending to offer yak.
theorem available_iff (x : Request) : available x = true ↔ Domain x := by
  have mid : ItMarkers.nonAgent (role x) = true := by
    apply (ItMarkers.exactNonAgent.iff_spec _).mpr
    refine ⟨?_,.inr ⟨.jha,rfl,rfl⟩⟩
    by_cases h : x.actor = x.party.id <;> simp [role,h]
  simp only [available,Bool.and_eq_true,admit_iff,mid,and_true,
    PastStems.exactYak.iff_spec,PastStems.Yak,DivStem.gives_iff]
  by_cases a : x.actor = x.party.id <;>
    simp [PastStems.Vacant,PastStems.ActionOrObject,PastStems.trial,frame,sarva,a,Domain]

def fallback (x : Request) :=
  PastStems.run PastStems.sap (PastStems.trial (frame x) .sap)

theorem fallback_iff (x : Request) :
    fallback x = true ↔ x.current = none ∧ x.actor = x.party.id := by
  simp only [fallback,PastStems.exactSap.iff_spec,PastStems.Sap,DivStem.gives_iff]
  by_cases a : x.actor = x.party.id <;>
    simp [PastStems.Stem,PastStems.Vacant,PastStems.Agent,PastStems.trial,frame,sarva,a]

def site (x : Request) : Site :=
  ⟨event x,if available x then [⟨source x,.yak⟩,⟨source x,.middle⟩] else []⟩

theorem proposed {x : Request} (d : Domain x) (e : Effect) (he : e = .yak ∨ e = .middle) :
    ClassMarkers.Proposed (host x.root) (site x) e ↔ x.actor = x.party.id := by
  change ClassMarkers.ObjectLike (loan x e) ∧
    Proposal.mk .analogy e ∈ (site x).proposals ↔ _
  rw [← ClassMarkers.exactObjectLike.iff_spec]
  change borrow x e = true ∧ _ ↔ _
  rw [borrow_iff _ _ he]
  constructor
  · exact fun h => h.1.1
  · intro a
    have p : Prior x := d.1.2.2.2.elim (fun h => h.2.2) (fun h => (h.1 a).elim)
    refine ⟨⟨a,d.1.2.2.1,p⟩,?_⟩
    rcases he with rfl | rfl <;> simp [site,(available_iff _).mpr d,source,a]

def veto (x : Request) := ClassMarkers.run ClassMarkers.suppress
  ⟨host x.root,site x,host x.root,source x,.yak⟩

def eastern (x : Request) := ClassMarkers.run ClassMarkers.eastern
  ⟨host x.root,site x,host x.root,"śyan",.active⟩

theorem veto_iff {x : Request} (d : Domain x) :
    veto x = true ↔ x.actor = x.party.id ∧ x.root = .bend := by
  simp only [veto,ClassMarkers.exactSuppress.iff_spec,ClassMarkers.Suppress,
    ClassMarkers.answer,ClassMarkers.same,proposed d .yak (.inl rfl)]
  by_cases h : x.actor = x.party.id <;> cases r : x.root <;>
    simp [source,h,host,key] <;> decide

theorem eastern_iff {x : Request} (d : Domain x) :
    eastern x = true ↔ x.actor = x.party.id ∧ x.root ≠ .bend := by
  simp only [eastern,ClassMarkers.exactEastern.iff_spec,ClassMarkers.Eastern,
    ClassMarkers.answer,ClassMarkers.same,proposed d .yak (.inl rfl),
    proposed d .middle (.inr rfl)]
  by_cases h : x.actor = x.party.id <;> cases r : x.root <;>
    simp [h,host,key] <;> decide

abbrev Pair := Sign × Pada

def choices (x : Request) : List Pair :=
  if available x then
    if veto x then
      if fallback x then [(.sap,.atmane)] else []
    else [(.yak,.atmane)] ++ (if eastern x then [(.syan,.parasmai)] else [])
  else []

/-- Independent distribution. No transferred operation on a true passive,
and no free mixing of a sign with the opposite ending. -/
def ReadingOf (x : Request) (c : Pair) :=
  (x.actor ≠ x.party.id ∧ c = (.yak,.atmane)) ∨
  (x.actor = x.party.id ∧
    ((x.root = .bend ∧ c = (.sap,.atmane)) ∨
     (x.root ≠ .bend ∧ (c = (.yak,.atmane) ∨ c = (.syan,.parasmai)))))

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.PastStems | priority | A veto on an inherited yak exposes the agent's own śap. The linked eastern branch instead replaces both proposals.
theorem priority {x : Request} (d : Domain x) :
    choices x = if x.actor = x.party.id then
      (if x.root = .bend then [(.sap,.atmane)] else [(.yak,.atmane),(.syan,.parasmai)])
    else [(.yak,.atmane)] := by
  by_cases h : x.actor = x.party.id <;> by_cases k : x.root = .bend <;>
    simp [choices,available_iff,d,veto_iff d,fallback_iff,d.2,eastern_iff d,h,k]

theorem choices_iff (x : Request) (c : Pair) :
    c ∈ choices x ↔ Domain x ∧ ReadingOf x c := by
  by_cases d : Domain x
  · rw [priority d,and_iff_right d]
    by_cases h : x.actor = x.party.id <;> by_cases k : x.root = .bend <;>
      simp [ReadingOf,h,k]
  · simp [choices,available_iff,d]

/-! ## The history of ya at the nasal boundary -/

abbrev Text := List Char

def citation (s : Sign) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,
   markers := (Markers.spell (Markers.deleted (StrideVoice.log s))).toList,
   out := [.sarvadhatuka]}

def signal (s : Sign) :=
  Naya.assignNg (citation s) (if s = .sap then .a else .y)
    ((citation s).markers.contains 'p')

def next (s : Sign) : StemChanges.Affix :=
  {tag := match s with | .sap => .sap | .yak => .yak | .syan => .syan,
   sounds := (PresentGrade.body (StrideVoice.log s)).toList,
   marks := if (citation s).markers.contains 'k' then ['k']
            else if Retention.fromClass (signal s) then ['N'] else []}

theorem marks (s : Sign) :
    (next s).marks = (match s with | .sap => [] | .yak => ['k'] | .syan => ['N']) ∧
    (next s).sounds = (if s = .sap then [] else ['y']) ++ ['a'] := by
  have ng : Retention.fromClass (signal s) = true ↔ s = .syan := by
    rw [Retention.exactClass.iff_spec]
    cases s <;> unfold Retention.classSpec <;> decide
  simp only [next,ng]
  cases s <;> exact ⟨rfl,rfl⟩

def nasal (s : Sign) : StemChanges.Middle :=
  {left := ['r','a'],penult := 'n',last := 'j',following := next s,out := ['r','a','j']}

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | drops_iff | The k of yak and the effective ṅ of apit śyan satisfy the same n-loss test for rañj by different histories.
theorem drops_iff (s : Sign) :
    StemChanges.edit StemChanges.Middle.applicable .drop (nasal s) = true ↔ s ≠ .sap := by
  rw [StemChanges.exactRegularN.iff_spec]
  have j : StemChanges.Hal 'j' := by unfold StemChanges.Hal StemChanges.Jhal; decide
  simp only [StemChanges.RegularN,StemChanges.General,StemChanges.Marked,StemChanges.Loss,
    nasal,j,(marks s).1]
  cases s <;> decide

def base : Root → Text
  | .bend => ['n','a','m'] | .extract => ['k','u','z'] | .dye => ['r','a','n','j']

def stem (r : Root) (s : Sign) :=
  let a := if r = .dye && StemChanges.edit StemChanges.Middle.applicable .drop (nasal s)
           then (nasal s).out else base r
  a ++ (next s).sounds

def residue : Root → Text
  | .bend => ['n','a','m'] | .extract => ['k','u','z'] | .dye => ['r','a','j']

def front (r : Root) (s : Sign) := residue r ++ (if s = .sap then [] else ['y'])

theorem stems {x : Request} {c : Pair} (h : ReadingOf x c) :
    stem x.root c.1 = front x.root c.1 ++ ['a'] := by
  have ok : c.1 = .sap → x.root = .bend := by
    rcases h with ⟨_,rfl⟩ | ⟨_,⟨r,rfl⟩ | ⟨_,rfl | rfl⟩⟩ <;> simp_all
  simp only [stem,Bool.and_eq_true,drops_iff,(marks c.1).2,front]
  cases r : x.root <;> cases s : c.1 <;> first | rfl | exact (nomatch (r.symm.trans (ok s)))

/-! ## Third plural after the effective class sign -/

def ending (p : Pada) :=
  VerbalStem.encode (Markers.endingText p (Personal.slot Markers.thirdPlural)).toList

def last (p : Pada) := if p = .atmane then 'e' else 'i'

theorem ending_eq (p : Pada) : ending p = ['J',last p] := by
  rw [ending,(Markers.realized Markers.thirdPlural p).1]
  cases p <;> rfl

def jh (b : Text) (p : Pada) : EndingChanges.Jh :=
  {domain := if p = .atmane then .middle else .active,host := b,
   focus := (ending p).headD '?',after := (ending p).tail,
   output := ['a','n','t'] ++ (ending p).tail}

theorem ant (b : Text) (p : Pada) :
    EndingChanges.defaultRun (jh (b ++ ['a']) p) = true := by
  apply (EndingChanges.exactAnt.iff_spec _).mpr
  refine ⟨?_,?_,?_,rfl⟩
  · cases p <;> simp [EndingChanges.Live,jh,ending_eq]
  · simp [EndingChanges.Doubled,jh]
  · rintro ⟨_,_,l,c,h,hc⟩
    change b ++ ['a'] = l ++ [c] at h
    have eq := congrArg List.getLast? h
    simp at eq
    exact hc eq.symm

/-- Only at an internal short-a junction do we use this adapter to
PresentGrade. Both the ending vowel and the whole ant edit are retained. -/
def join (b : Text) (p : Pada) : Option String :=
  let j := jh b p
  if EndingChanges.defaultRun j && b.getLast? == some 'a' &&
      j.output.head? == some 'a' && PresentGrade.coalesces .a then
    some (String.mk (b.dropLast ++ j.output))
  else none

-- connects: Panini.Certified.EndingChanges | Panini.Whole.PresentGrade | join_eq | The a-final host blocks middle at, and the resulting ant supplies the right vowel for internal pararūpa.
theorem join_eq (b : Text) (p : Pada) :
    join (b ++ ['a']) p = some (String.mk (b ++ ['a','n','t',last p])) := by
  have out : (jh (b ++ ['a']) p).output = ['a','n','t',last p] := by
    simp [jh,ending_eq]
  simp [join,ant,out,PresentGrade.coalesces_iff]

/-- A premature at test on the bare consonant-final root succeeds.
After any real intervening sign this proposal fails. -/
def weak (b : Text) : EndingChanges.Jh :=
  {jh b .atmane with output := ['a','t'] ++ (ending .atmane).tail}

theorem timing (r : Root) (s : Sign) :
    EndingChanges.middleRun (weak (base r)) = true ∧
    EndingChanges.middleRun (weak (stem r s)) = false := by
  constructor
  · apply (EndingChanges.exactMiddle.iff_spec _).mpr
    refine ⟨⟨rfl,.inr (.inl rfl)⟩,⟨rfl,rfl,?_⟩,rfl⟩
    cases r
    · exact ⟨['n','a'],'m',rfl,by decide⟩
    · exact ⟨['k','u'],'z',rfl,by decide⟩
    · exact ⟨['r','a','n'],'j',rfl,by decide⟩
  · rw [Bool.eq_false_iff]
    intro hg
    obtain ⟨_,⟨_,_,l,c,h,hc⟩,_⟩ := (EndingChanges.exactMiddle.iff_spec _).mp hg
    change stem r s = l ++ [c] at h
    have eq := congrArg List.getLast? h
    simp [stem,(marks s).2] at eq
    exact hc eq.symm

def form (r : Root) (c : Pair) :=
  String.mk (front r c.1 ++ ['a','n','t',last c.2])

def spell (r : Root) (c : Pair) := join (stem r c.1) c.2

theorem continues {x : Request} {c : Pair} (m : c ∈ choices x) :
    spell x.root c = some (form x.root c) := by
  rw [spell,stems ((choices_iff x c).mp m).2,join_eq]
  rfl

/-! ## Complete traces and the ambiguity result

The trace records the source of the two original proposals and the
winning sign and series. No operation may choose another participant. -/

abbrev Trace := Source × Pair

def run (x : Request) : List (Trace × String) :=
  (choices x).flatMap fun c =>
    (spell x.root c).toList.map fun w => ((source x,c),w)

def Derives (x : Request) (t : Trace) (w : String) :=
  Domain x ∧ t.1 = source x ∧ ReadingOf x t.2 ∧
  Agreement.CertifiedChoice x.party x.associate t.2.2
    (Agreement.make t.2.2 .prathama .bahu) ∧ w = form x.root t.2

theorem agreement {x : Request} (d : Domain x) (p : Pada) :
    Agreement.CertifiedChoice x.party x.associate p (Agreement.make p .prathama .bahu) :=
  (Agreement.controls ..).mpr ⟨d.1.2.1,rfl⟩

theorem result (x : Request) :
    run x = (choices x).map fun c => ((source x,c),form x.root c) := by
  rw [run]
  generalize h : choices x = cs
  have all : ∀ c ∈ cs, spell x.root c = some (form x.root c) :=
    fun _ m => continues (h.symm ▸ m)
  clear h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun z m => all z (List.mem_cons_of_mem c m))
    rw [List.flatMap_cons,all c List.mem_cons_self,tail]
    rfl

-- connects: Panini.Certified.ClassMarkers | Panini.Whole.Agreement | run_iff | Only an aligned self-agent can switch the same plural controller from jha to jhi together with śyan.
-- connects: Panini.Whole.StrideVoice | Panini.Certified.StemChanges | run_iff | The actual selected sign log feeds the penultimate nasal test before the plural junction.
theorem run_iff (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  rw [result,List.mem_map]
  constructor
  · rintro ⟨c,m,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨d,h⟩ := (choices_iff x c).mp m
    exact ⟨d,rfl,h,agreement d _,rfl⟩
  · rcases t with ⟨o,c⟩
    rintro ⟨d,e,h,_,rfl⟩
    exact ⟨c,(choices_iff _ _).mpr ⟨d,h⟩,Prod.ext (Prod.ext e.symm rfl) rfl⟩

theorem progress (x : Request) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · intro d
    have actual : ∃ c, c ∈ choices x := by
      rw [priority d]
      split
      · split <;> exact ⟨_,List.mem_cons_self⟩
      · exact ⟨_,List.mem_cons_self⟩
    obtain ⟨c,m⟩ := actual
    exact ⟨(source x,c),form x.root c,d,rfl,((choices_iff _ _).mp m).2,agreement d _,rfl⟩
  · exact fun ⟨_,_,h⟩ => h.1

def grammar : Pass Request Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

def words (x : Request) := grammar.outputs x

theorem words_iff (x : Request) (w : String) :
    w ∈ words x ↔ ∃ t, Derives x t w := grammar.realizes _ _

theorem outputs (x : Request) :
    words x = (choices x).map (form x.root) := by
  change (run x).map Prod.snd = _
  rw [result,List.map_map]
  rfl

/-- Only finite list scans and nonrecursive tests precede the two
possible branches. Each has exactly one continuation. -/
theorem bounded (x : Request) : (run x).length ≤ 2 := by
  rw [result,List.length_map]
  by_cases d : Domain x
  · rw [priority d]
    split
    · split <;> decide
    · decide
  · simp [choices,available_iff,d]

/-- Compare two licensed histories at the same root, allowing even the
counts of the two plural groups to differ. Recover precisely the shared
word, or certify that no overlap is possible. -/
theorem overlap_iff {x y : Request} (dx : Domain x) (dy : Domain y)
    (a : x.actor = x.party.id) (p : y.actor ≠ y.party.id) (same : x.root = y.root)
    (w : String) :
    w ∈ words x ∧ w ∈ words y ↔ x.root ≠ .bend ∧ w = form x.root (.yak,.atmane) := by
  rw [outputs,outputs,priority dx,priority dy,if_pos a,if_neg p,← same]
  cases r : x.root
  · have diff : form .bend (.sap,.atmane) ≠ form .bend (.yak,.atmane) := by decide
    simp only [if_true,List.map_singleton,List.mem_singleton,ne_eq,not_true_eq_false,false_and]
    exact iff_of_false (fun k => diff (k.1.symm.trans k.2)) id
  · simp
    exact Or.inl
  · simp
    exact Or.inl

def change : Root → String
  | .bend => "bending of the sticks"
  | .extract => "peeling of the feet"
  | .dye => "colouring of the cloths"

def selfEvent (r : Root) : Request :=
  {root := r,time := ⟨10,6,4,⟨9,some 2⟩,[]⟩,party := ⟨7,3⟩,actor := 7,bearer := 7,
   process := change r,prior := [(key r,⟨7,.object,change r,7⟩)]}

def passive (r : Root) := {selfEvent r with actor := 9,object := some 7,prior := []}

theorem predictions :
    words (selfEvent .bend) = ["namante"] ∧ words (passive .bend) = ["namyante"] ∧
    words (selfEvent .extract) = ["kuzyante","kuzyanti"] ∧
    words (selfEvent .dye) = ["rajyante","rajyanti"] ∧
    words (passive .dye) = ["rajyante"] := by decide +kernel

theorem controls :
    words {selfEvent .dye with prior := [(key .dye,⟨7,.instrument,change .dye,7⟩)]} = [] ∧
    words {selfEvent .dye with prior := [(key .extract,⟨7,.object,change .dye,7⟩)]} = [] ∧
    words {selfEvent .dye with bearer := 8} = [] ∧
    words {selfEvent .dye with process := "another"} = [] ∧
    words {passive .bend with object := some 6} = [] ∧
    words {selfEvent .extract with party := ⟨7,2⟩} = [] ∧
    words {selfEvent .dye with current := some .sap} = [] ∧
    ((Source.analogy,Sign.yak,Pada.parasmai),"rajyanti") ∉ run (selfEvent .dye) ∧
    "ranjyanti" ∉ words (selfEvent .dye) ∧ "rajyanti" ∉ words (passive .dye) ∧
    "namyante" ∉ words (selfEvent .bend) := by decide +kernel

end Panini.Whole.BanTheme
