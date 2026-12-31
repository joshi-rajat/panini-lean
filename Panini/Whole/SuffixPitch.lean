import Panini.Whole.Descendant
import Panini.Whole.Replica
import Panini.Whole.KinName
import Panini.Certified.Bases
import Panini.Certified.StemEndings

/-!
# When the later ñ-it accent survives

Follow the two lineages illustrated together under 4.1.98 and 5.3.113.
The first derivative in cphañ already bears two markers. In the same
sense a masculine derivative receives a *new* ñya. Its own plural
elides this outer layer. A surviving outer ñya has the later initial
accent. On exposure of the inner cphañ, 6.1.164 specifically restores
6.1.163 against the otherwise applicable 6.1.197 on that same layer.
This distinction is explicit in the Kāśikā and Nyāsa on 4.1.98.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm

Input uses the analyzed genitive of FamilyNames, with the referent of
the derivative indexed by its head. A positive count can belong to
another referent. We follow the svārtha branch, excluding association
readings, feminine usage, other names and homonyms. The result is the
SLP1 stem before inflection, with one independent accent in vowel
order. No dependent svarita, compound or sentence pass is included.
-/

namespace Panini.Whole.SuffixPitch
open Batch Certified
open FamilyNames (Family Descent Eligible Gotra)
open B132 (Pattern acute)
open AccentBases (CitSecondary Nasal size)

def Known (s : String) := s = "kuñja" ∨ s = "bradhna"

/-! ## Two marker logs, kept separate even where their ñ agrees

Only the letters occurring in these citations and bases are converted.
The vowel length is projected out in the Śivasūtra alphabet.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

def alphabet : Char → Sound
  | 'c' => .c | 'Y' => .«ñ» | 'P' => .ph | 'y' => .y
  | 'k' => .k | 'u' => .u | 'j' => .j | 'b' => .b | 'r' => .r
  | 'D' => .dh | 'n' => .n | 'O' => .au | _ => .a

def phone : Char → B008.Phone
  | 'c' => .c (.stop .palatal .voiceless)
  | 'Y' => .c (.stop .palatal .nasal)
  | 'P' => .c (.stop .labial .voicelessAsp)
  | 'y' => .c .y
  | _ => B008.oral .a

def start (xs : List Char) : RemainingVoices.MarkQuery :=
  ⟨.affix .other,true,xs.map alphabet,0,alphabet (xs.headD 'a')⟩

def finish (xs : List Char) : ItMarkers.Site :=
  { domain := .affix true false, text := xs.map phone, pos := xs.length - 1,
    span := xs.getLast?.toList.map phone }

structure Log where
  first : List Char
  body : List Char
  last : List Char
  deriving DecidableEq

def Log.marks (m : Log) := m.first ++ m.last

def release (xs : List Char) : Log :=
  let left := RemainingVoices.markRun (start xs)
  let right := ItMarkers.atEnd .mark (finish xs)
  let tail := if left then xs.tail else xs
  ⟨if left then xs.take 1 else [], if right then tail.dropLast else tail,
    if right then xs.getLast?.toList else []⟩

def Marked (xs : List Char) (l : Log) : Prop :=
  xs = l.first ++ l.body ++ l.last ∧
  (RemainingVoices.markSpec (start xs) ↔ l.first = xs.take 1) ∧
  (ItMarkers.finalSpec (finish xs) ↔ l.last = xs.getLast?.toList) ∧
  ItMarkers.deletionSpec ⟨(l.first.map fun c => .it (phone c) []) ++
    (l.body.map fun c => .sound (phone c)) ++ (l.last.map fun c => .it (phone c) []),
    l.body.map phone⟩

def citation (a : String) :=
  if a == "cphañ" then "cPaY".toList else if a == "ñya" then "Yya".toList else []

def original (s : String) :=
  if s == "kuñja" then "kuYja".toList else if s == "bradhna" then "braDna".toList else []

structure Segment where
  left : String
  right : String
  marks : List Char
  deriving DecidableEq

def Segment.text (m : Segment) := m.left ++ m.right

def edge (xs : List Char) (a : String) (ending marks : List Char) : Bases.Edge :=
  ⟨xs.map alphabet,some
    {family := .afterSupThroughKap a, onset := alphabet (ending.headD ' '),
     markers := marks.map alphabet},.bha⟩

def boundary (xs : List Char) (a : String) (ending marks : List Char) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (edge xs a ending marks),xs.dropLast,xs.getLast?.getD ' ',
    {exposed := ending},xs.dropLast⟩

def raised (xs marks : List Char) :=
  if marks.contains 'Y' then KinName.strengthen xs else xs

def attach (xs : List Char) (a : String) : Segment :=
  let l := release (citation a)
  let ending := KinName.expand l.body
  let base := raised xs l.marks
  let cut := boundary base a ending l.marks
  ⟨String.mk (if StemEndings.elideAI cut then cut.out else base),String.mk ending,l.marks⟩

def gradeSite (xs : List Char) (m : Segment) : VerbAlternation.Site :=
  let onset := xs.takeWhile (fun c => !B132.isVowel c)
  let tail := xs.drop onset.length
  { left := onset, trial := tail.headD ' ', right := tail.tail,
    a := {cls := .taddhita,text := m.right.toList, marks := if m.marks.contains 'Y' then [.ny] else []},
    out := m.left.toList ++ ['a'] }

/-- Independent sites for the exposed onset, ñ-triggered grade and
loss of final a. Each is on the same host and surviving exponent. -/
def Spelled (xs : List Char) (a : String) (m : Segment) : Prop :=
  let l := release (citation a)
  let base := m.left.toList ++ ['a']
  let ending := m.right.toList
  Marked (citation a) l ∧ m.marks = l.marks ∧
  (if a = "cphañ" then EndingChanges.InitialChange ⟨.otherAffix,l.body,[],ending⟩
   else ending = l.body) ∧
  VerbAlternation.Initial (gradeSite xs m) ∧
  Bases.bhaSpec (edge base a ending m.marks) ∧
  StemEndings.elideAI (boundary base a ending m.marks) = true

def inner (s : String) := attach (original s) "cphañ"
def outer (s : String) := attach (inner s).text.toList "ñya"

theorem sound_changes {s : String} (k : Known s) :
    Spelled (original s) "cphañ" (inner s) ∧
    Spelled (inner s).text.toList "ñya" (outer s) := by
  simp only [Spelled,Marked,← RemainingVoices.exactCutu.iff_spec,
    ← ItMarkers.exactFinal.iff_spec,← ItMarkers.exactDeletion.iff_spec,
    ← EndingChanges.exactInitial.iff_spec,← VerbAlternation.exactInitial.iff_spec,
    ← Bases.exactBha.iff_spec,StemEndings.exactAI.iff_spec]
  rcases k with rfl | rfl <;> decide

/-! ## A genitive source followed by a self-denoting derivative -/

structure Request where
  family : Family
  number : Nat
  counted : Nat
  intended : Nat

def Domain (q : Request) :=
  Known q.family.stem ∧ 0 < q.number ∧ Descent q.family.toFrame ∧
    q.family.grade = .gotra ∧ q.family.history = [] ∧ q.family.feminine = false ∧
    q.intended = q.family.head

def Own (q : Request) := 3 ≤ q.number ∧ q.intended = q.counted

def proposal (q : Request) : Descendant.Form := (q.family.stem,.«cphañ»)

def beginAt (q : Request) :=
  ["kuñja","bradhna"].contains q.family.stem && decide (0 < q.number) &&
    FamilyNames.kunja (Descendant.ask {family := q.family} (proposal q))

theorem began (q : Request) :
    beginAt q = true ↔ Known q.family.stem ∧ 0 < q.number ∧ Eligible q.family ∧ Gotra q.family := by
  have included (h : Known q.family.stem) : q.family.stem ∈ FamilyNames.kunjadi := by
    rcases h with h|h <;> rw [h] <;> decide
  simp only [beginAt,Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,decide_eq_true_eq,FamilyNames.exactKunja.iff_spec,
    FamilyNames.kunjaReading,Descendant.ask,FamilyNames.Offer,proposal,
    FamilyNames.attach,FeminineDerivations.Descent.atBase,and_true,and_assoc]
  exact and_congr_right fun k => by simp [included k]

/-- The inner proposal is actually among the winners in the existing
descent grammar. No later youth loss can remove it at this handoff. -/
theorem selected (q : Request) (h : beginAt q = true) :
    Descendant.record {family := q.family} (proposal q) false ∈
      Descendant.grammar.run {family := q.family} := by
  obtain ⟨_,_,e,g⟩ := (began q).mp h
  have k := FamilyNames.exactKunja.iff_spec
    (Descendant.ask {family := q.family} (proposal q))
  rw [Descendant.record,Descendant.derivation]
  rw [beginAt,Bool.and_eq_true] at h
  refine ⟨e,.inl (.inl (k.mp h.2)),rfl,.inl ?_,rfl⟩
  rw [Descendant.due_iff]
  rintro ⟨_,a,b⟩
  change q.family.grade = .young at a
  change q.family.feminine = false at b
  simp [Gotra,a,b] at g

def useAt (q : Request) : Replica.Usage :=
  { source :=
      {word := (inner q.family.stem).text, lastAffix := some "cphañ",
       source := q.family.stem, descentGotra := true, feminine := q.family.feminine,
       stemSense := q.family.head, requestedSense := q.intended},
    number := q.number, counted := q.counted }

abbrev Trace := B114.Grant × List String

def events (q : Request) : List Trace :=
  if beginAt q then Replica.groups (useAt q) else []

def Path (q : Request) (t : Trace) :=
  t.1 = ⟨113,.nya⟩ ∧
    ((Own q ∧ t.2 = [(inner q.family.stem).text]) ∨
      (¬Own q ∧ t.2 = [(inner q.family.stem).text,"ñya"]))

private theorem survives (q : Request) (g : B114.Grant) :
    Replica.Survives (useAt q).source g ↔
      q.intended = q.family.head ∧ q.family.feminine = false ∧ g = ⟨113,.nya⟩ := by
  simp [Replica.Survives,Replica.Independent,Replica.Named,useAt,
    Diminutives.pugaSpec,Diminutives.vrataSpec,Diminutives.lineageSpec,
    Diminutives.wolfSpec,Diminutives.associatedSpec,Diminutives.pairedSpec,
    Diminutives.regionalSpec,Diminutives.Armed,Diminutives.Same]

theorem events_iff (q : Request) (t : Trace) :
    t ∈ events q ↔ Domain q ∧ Path q t := by
  rcases t with ⟨g,ps⟩
  have a : (g,ps) ∈ events q ↔ beginAt q = true ∧ (g,ps) ∈ Replica.groups (useAt q) := by
    cases h : beginAt q <;> simp [events,h]
  rw [a,began,Replica.collectives,survives]
  constructor
  · rintro ⟨⟨k,n,e,gr⟩,⟨eq,f,rfl⟩,p⟩
    have z : q.family.grade = .gotra := gr.resolve_right (by simp [f])
    have hist : q.family.history = [] := by simpa [Eligible,z] using e.2
    exact ⟨⟨k,n,e.1,z,hist,f,eq⟩,rfl,by
      simpa [Replica.OwnPlural,useAt,Replica.spelling,Own,f] using p⟩
  · rintro ⟨⟨k,n,d,z,hist,f,eq⟩,rfl,p⟩
    exact ⟨⟨k,n,⟨d,.inr (.inr (.inl ⟨z,hist⟩))⟩,.inl z⟩,⟨eq,f,rfl⟩,by
      simpa [Replica.OwnPlural,useAt,Replica.spelling,Own,f] using p⟩

/-- Reopen the inner log only when the outer occurrence disappeared.
The visible new suffix and its host are both read from the returned tape. -/
def exposed (q : Request) (t : Trace) :=
  match t.2 with
  | [s,a] => attach s.toList a
  | _ => inner q.family.stem

def Effective (q : Request) (m : Segment) :=
  (Own q ∧ m = inner q.family.stem) ∨ (¬ Own q ∧ m = outer q.family.stem)

theorem exposed_iff {q : Request} {t : Trace} (h : Path q t) (m : Segment) :
    m = exposed q t ↔ Effective q m := by
  rcases h.2 with ⟨p,e⟩ | ⟨p,e⟩ <;> simp [Effective,p,exposed,e,outer]

def layer : Pass Request Trace Segment where
  accepts := Domain
  allows q t m := Domain q ∧ Path q t ∧ Effective q m
  run q := (events q).map fun t => (t,exposed q t)
  checked := by
    intro q t m
    rw [List.mem_map]
    constructor
    · rintro ⟨u,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨d,p⟩ := (events_iff _ _).mp h
      exact ⟨d,p,(exposed_iff p _).mp rfl⟩
    · rintro ⟨d,p,w⟩
      exact ⟨t,(events_iff _ _).mpr ⟨d,p⟩,Prod.ext rfl ((exposed_iff p _).mpr w).symm⟩
  progress := by
    intro q
    constructor
    · intro d
      by_cases p : Own q
      · exact ⟨(⟨113,.nya⟩,[(inner q.family.stem).text]),_,d,⟨rfl,.inl ⟨p,rfl⟩⟩,.inl ⟨p,rfl⟩⟩
      · exact ⟨(⟨113,.nya⟩,[(inner q.family.stem).text,"ñya"]),_,d,
          ⟨rfl,.inr ⟨p,rfl⟩⟩,.inr ⟨p,rfl⟩⟩
    · rintro ⟨_,_,d,_⟩
      exact d

/-! ## Same-layer competition on an arbitrary overt taddhita

Both candidates use the same vowel tier. The specific c-it rule is
queried on the position supplied by the general c-it rule. A ñ-it or
n-it can win only if the specific c-it exception has no proposal.
-/

def form (m : Segment) : AccentBases.Form :=
  {base := m.left, ending := m.right, markers := m.marks, taddhita := true}

inductive Ground where | cit | nasal
  deriving DecidableEq

abbrev Output := String × Pattern

def Ready (m : Segment) :=
  0 < size (form m) ∧ ('c' ∈ m.marks ∨ 'Y' ∈ m.marks ∨ 'n' ∈ m.marks)

def Winner (m : Segment) (g : Ground) (o : Output) :=
  o.1 = m.text ∧
  match g with
  | .cit => CitSecondary ⟨form m,o.2⟩
  | .nasal => Nasal ⟨form m,o.2⟩ ∧ ¬ ∃ p, CitSecondary ⟨form m,p⟩

def lastPeak (m : Segment) := acute (size (form m) - 1) 0
def firstPeak (m : Segment) := acute 0 (size (form m) - 1)

def vote (m : Segment) : List (Ground × Output) :=
  let a : AccentBases.Ask := ⟨form m,lastPeak m⟩
  if AccentBases.cit a && AccentBases.markedSecondary a 'c' then
    [(.cit,m.text,a.out)]
  else if AccentBases.nasal ⟨form m,firstPeak m⟩ then
    [(.nasal,m.text,firstPeak m)]
  else []

private theorem specific (m : Segment) (p : Pattern) :
    CitSecondary ⟨form m,p⟩ ↔
      'c' ∈ m.marks ∧ 0 < size (form m) ∧ p = lastPeak m := by
  have lt : size (form m) - 1 < size (form m) ↔ 0 < size (form m) := by omega
  have sub : size (form m) - (size (form m) - 1) - 1 = 0 := by omega
  simp only [CitSecondary,AccentBases.Cit,AccentBases.Ult,AccentBases.Peak,lt,sub,
    lastPeak,show (form m).taddhita = true from rfl,show (form m).elided = false from rfl,
    show (form m).markers = m.marks from rfl,true_and]

private theorem nasal (m : Segment) (p : Pattern) :
    Nasal ⟨form m,p⟩ ↔
      ('Y' ∈ m.marks ∨ 'n' ∈ m.marks) ∧ 0 < size (form m) ∧ p = firstPeak m := by
  simp only [Nasal,AccentBases.Initial,AccentBases.Peak,Nat.sub_zero,firstPeak,
    show (form m).elided = false from rfl,show (form m).markers = m.marks from rfl,true_and]

theorem vote_iff (m : Segment) (g : Ground) (o : Output) :
    (g,o) ∈ vote m ↔ Winner m g o := by
  have v (p : Pattern) : AccentBases.Cit ⟨form m,p⟩ ↔ CitSecondary ⟨form m,p⟩ :=
    ⟨fun t => ⟨rfl,t⟩,And.right⟩
  rcases o with ⟨s,p⟩
  by_cases a : 0 < size (form m) <;> by_cases b : 'c' ∈ m.marks <;>
    by_cases c : 'Y' ∈ m.marks ∨ 'n' ∈ m.marks <;> cases g <;>
    simp [vote,Winner,AccentBases.exactCit.iff_spec,AccentBases.exactCitSecondary.iff_spec,
      AccentBases.exactNasals.iff_spec,v,specific,nasal,a,b,c]

def pitch : Pass Segment Ground Output where
  accepts := Ready
  allows := Winner
  run := vote
  checked := vote_iff
  progress := by
    intro m
    constructor
    · rintro ⟨n,h⟩
      by_cases k : 'c' ∈ m.marks
      · exact ⟨.cit,(m.text,lastPeak m),rfl,(specific _ _).mpr ⟨k,n,rfl⟩⟩
      · exact ⟨.nasal,(m.text,firstPeak m),rfl,
          (nasal _ _).mpr ⟨h.resolve_left k,n,rfl⟩,by simp [specific,k]⟩
    · rintro ⟨g,o,_,e⟩
      cases g with
      | cit =>
        obtain ⟨c,n,_⟩ := (specific m o.2).mp e
        exact ⟨n,.inl c⟩
      | nasal =>
        obtain ⟨c,n,_⟩ := (nasal m o.2).mp e.1
        exact ⟨n,.inr c⟩

/-- Even an individually licensed initial proposal loses to the
express final accent on an overt cphañ. This works for arbitrary
bases, endings and additional markers, at two or more nuclei. -/
theorem displaced (m : Segment) (n : 2 ≤ size (form m))
    (h : 'c' ∈ m.marks) (y : 'Y' ∈ m.marks) :
    Nasal ⟨form m,firstPeak m⟩ ∧ firstPeak m ≠ lastPeak m ∧
    ∀ g o, (g,o) ∈ vote m ↔ g = .cit ∧ o = (m.text,lastPeak m) := by
  have pos : 0 < size (form m) := by omega
  refine ⟨(nasal _ _).mpr ⟨.inl y,pos,rfl⟩,B132.different_sites (by omega),?_⟩
  rintro g ⟨s,p⟩
  rw [vote_iff]
  cases g <;> simp [Winner,specific,h,pos]

/-! ## Composition and a criterion independent of the trace -/

theorem feeds : layer.Feeds pitch := by
  intro q t m h
  have k : Known q.family.stem := h.1.1
  have eff : Effective q m := h.2.2
  change Ready m
  rcases eff with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases k with k|k <;> rw [k] <;> unfold Ready <;> decide

abbrev Record := Trace × Segment × Ground

def grammar : Pass Request Record Output := layer.chain pitch feeds

def Derives (q : Request) (r : Record) (o : Output) :=
  Domain q ∧ Path q r.1 ∧ Effective q r.2.1 ∧ Winner r.2.1 r.2.2 o

-- connects: Panini.Whole.Replica | Panini.Certified.AccentBases | derivation | Use the surviving tape of the actual tadrāja grant to set the domain of competing c-it and ñ-it pitches.
theorem derivation (q : Request) (r : Record) (o : Output) :
    (r,o) ∈ grammar.run q ↔ Derives q r o := by
  rw [grammar.checked]
  change (Domain q ∧ Path q r.1 ∧ Effective q r.2.1) ∧ Winner r.2.1 r.2.2 o ↔ _
  simp only [Derives,and_assoc]

/-- Validate segmental history on the actual exposed layer. In the
plural branch the second loss of a would be spurious. -/
def History (q : Request) (m : Segment) :=
  Spelled (original q.family.stem) "cphañ" (inner q.family.stem) ∧
  (if m.marks = ['Y'] then Spelled (inner q.family.stem).text.toList "ñya" m
   else m = inner q.family.stem)

-- connects: Panini.Whole.Descendant | Panini.Certified.ItMarkers | replay | Reconstruct the selected descent layer and the marker and sound operations underlying every accent-bearing segment.
theorem replay {q : Request} {r : Record} {o : Output} (h : (r,o) ∈ grammar.run q) :
    Descendant.record {family := q.family} (proposal q) false ∈
      Descendant.grammar.run {family := q.family} ∧ History q r.2.1 := by
  obtain ⟨d,_,e,_⟩ := (derivation q r o).mp h
  have gotra : Gotra q.family := .inl d.2.2.2.1
  have elig : Eligible q.family :=
    ⟨d.2.2.1,.inr (.inr (.inl ⟨d.2.2.2.1,d.2.2.2.2.1⟩))⟩
  have a := sound_changes d.1
  refine ⟨selected q ((began q).mpr ⟨d.1,d.2.1,elig,gotra⟩),a.1,?_⟩
  rcases e with ⟨_,e⟩|⟨_,e⟩
  · have different : (inner q.family.stem).marks ≠ ['Y'] := by
      change ['c','Y'] ≠ ['Y']
      decide
    rw [e,if_neg different]
  · rw [e,if_pos (by rfl)]
    exact a.2

/-- The two attested host allomorphs. The criterion below refers
directly to the caller's case, number and reference data, and to
surface segment and vowel sequences. It uses no generated records. -/
def host (s : String) := if s = "kuñja" then "kOYj" else "brADn"

def Result (q : Request) (o : Output) :=
  Domain q ∧
   ((Own q ∧ o = (host q.family.stem ++ "Ayana",[.low,.low,.low,.udatta])) ∨
    (¬ Own q ∧ o = (host q.family.stem ++ "Ayanya",[.udatta,.low,.low,.low])))

private theorem placements {s : String} (k : Known s) (g : Ground) (o : Output) :
    (Winner (inner s) g o ↔
      g = .cit ∧ o = (host s ++ "Ayana",[.low,.low,.low,.udatta])) ∧
    (Winner (outer s) g o ↔
      g = .nasal ∧ o = (host s ++ "Ayanya",[.udatta,.low,.low,.low])) := by
  have a : vote (inner s) =
      [(.cit,host s ++ "Ayana",[.low,.low,.low,.udatta])] := by
    rcases k with rfl|rfl <;> decide
  have b : vote (outer s) =
      [(.nasal,host s ++ "Ayanya",[.udatta,.low,.low,.low])] := by
    rcases k with rfl|rfl <;> decide
  simp only [← vote_iff,a,b,List.mem_singleton,Prod.mk.injEq,and_self]

-- connects: Panini.Certified.FamilyNames | Panini.Certified.AccentBases | exact | Derive exactly the two lineage stem patterns from analyzed descent, positive count, its bearer and the intended sense, without any input accent or suffix decision.
theorem exact (q : Request) (o : Output) :
    o ∈ grammar.outputs q ↔ Result q o := by
  rw [grammar.realizes]
  simp only [← grammar.checked,derivation]
  constructor
  · rintro ⟨⟨t,m,g⟩,d,_,e,w⟩
    change Effective q m at e
    change Winner m g o at w
    refine ⟨d,?_⟩
    rcases e with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact .inl ⟨p,((placements d.1 g o).1.mp w).2⟩
    · exact .inr ⟨p,((placements d.1 g o).2.mp w).2⟩
  · rintro ⟨d,⟨p,e⟩|⟨p,e⟩⟩
    · exact ⟨((⟨113,.nya⟩,[(inner q.family.stem).text]),inner q.family.stem,.cit),d,
        ⟨rfl,.inl ⟨p,rfl⟩⟩,.inl ⟨p,rfl⟩,(placements d.1 .cit o).1.mpr ⟨rfl,e⟩⟩
    · exact ⟨((⟨113,.nya⟩,[(inner q.family.stem).text,"ñya"]),outer q.family.stem,.nasal),d,
        ⟨rfl,.inr ⟨p,rfl⟩⟩,.inr ⟨p,rfl⟩,(placements d.1 .nasal o).2.mpr ⟨rfl,e⟩⟩

theorem productive (q : Request) : grammar.run q ≠ [] ↔ Domain q :=
  (grammar.productive q).symm

/-- A surviving ñya and a wrongly retained inner ñ-it have the same
initial contour. Recover absence of the suffix's *own* plurality from
the accent alone on any licensed output. -/
theorem recover {q : Request} {o : Output} (h : o ∈ grammar.outputs q) :
    o.2.head? = some .udatta ↔ ¬ Own q := by
  rcases ((exact _ _).mp h).2 with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> simp [p]

/-! ## Termination and uniqueness

The two passes are acyclic. The only variable-sized searches are
finite list operations and the structural first-vowel scan. At
most one self-sense grant survives for this individual source, and
the accent vote returns at most one result on each grant.
-/

private theorem events_bound (q : Request) : (events q).length ≤ 1 := by
  unfold events
  split
  · rw [Replica.groups,List.length_map]
    simp [Replica.grants,Replica.independent,Replica.named,useAt,Diminutives.puga,
      Diminutives.vrata,Diminutives.lineage,Diminutives.regional,Diminutives.wolf,
      Diminutives.associated,Diminutives.paired,Diminutives.warriors,Diminutives.give]
    split <;> simp
  · decide

private theorem pitch_bound (xs : List Segment) :
    (xs.flatMap pitch.outputs).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons m ms ih =>
    have one : (pitch.outputs m).length ≤ 1 := by
      simp only [pitch,Pass.outputs,List.length_map,vote]
      split
      · simp
      · split <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem bounded (q : Request) : (grammar.run q).length ≤ 1 := by
  have h : (grammar.outputs q).length ≤ 1 := by
    rw [grammar,Pass.outputs_chain]
    exact Nat.le_trans (pitch_bound _) (by simpa [layer,Pass.outputs] using events_bound q)
  simpa [Pass.outputs] using h

theorem unique (q : Request) : (grammar.run q).length = 1 ↔ Domain q := by
  rw [← productive,← List.length_pos_iff]
  have h := bounded q
  omega

/-! ## Witnesses and controls -/

private def sample (s : String) (n : Nat) : Request :=
  {family := {stem := s, grade := .gotra}, number := n, counted := 2, intended := 2}

theorem witnesses :
    grammar.outputs (sample "kuñja" 1) = [("kOYjAyanya",[.udatta,.low,.low,.low])] ∧
    grammar.outputs (sample "kuñja" 3) = [("kOYjAyana",[.low,.low,.low,.udatta])] ∧
    grammar.outputs (sample "bradhna" 2) = [("brADnAyanya",[.udatta,.low,.low,.low])] ∧
    grammar.outputs (sample "bradhna" 7) = [("brADnAyana",[.low,.low,.low,.udatta])] := by
  decide

theorem controls :
    grammar.outputs {sample "kuñja" 3 with counted := 7} =
      [("kOYjAyanya",[.udatta,.low,.low,.low])] ∧
    ("kOYjAyana",[.udatta,.low,.low,.low]) ∉ grammar.outputs (sample "kuñja" 3) ∧
    ("kOYjAyanya",[.low,.low,.low,.udatta]) ∉ grammar.outputs (sample "kuñja" 1) ∧
    grammar.outputs {sample "kuñja" 3 with family.grade := .immediate} = [] ∧
    grammar.outputs {sample "kuñja" 3 with family.governor := 9} = [] ∧
    grammar.outputs {sample "kuñja" 3 with family.feminine := true} = [] ∧
    grammar.outputs {sample "kuñja" 3 with intended := 7} = [] ∧
    grammar.outputs (sample "kuñja" 0) = [] ∧
    grammar.outputs (sample "kuñjara" 3) = [] := by decide

end Panini.Whole.SuffixPitch
