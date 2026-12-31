import Panini.Whole.Descendant
import Panini.Whole.KinName
import Panini.Grammar.Phonemes
import Panini.Certified.Technical
import Panini.Certified.StemEndings

/-!
# What the new descent layer can do to its host

Take the entire choice and young-luk relation of Whole.Descendant, with
the same limitations on rank, lexical competition and prospective contact.
The spelling supplied for each winning *edited* key is checked back
against IAST. It represents an ordinary simple bha base with its prior
layers already realized. The new layer alone can trigger these operations.
All winners must have usable spellings, so a missing analysis cannot
silently remove the less convenient of two alternatives.

Compute first-vowel vṛddhi with the marker still known, expand the exposed
suffix, and apply the ordinary final a/ā/i/ī deletion to the raised base.
Keep the chosen position even for an already strong vowel. The result is
a pair of constituents at this stage. No n- or u-final treatment,
special retention, alternate placement under 7.3, subsequent junction,
retroflexion, accent, inflection or next affix is inferred. Interpret the
concatenation as a stem only where no such further operation is due.

Kāśikā on 4.1.90–103, especially young phak on dākṣi and the two
derivations from the old lineage name Droṇa
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
The restriction on aṅga effects after luk at 1.1.63
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
The displacement of final and penultimate proposals at 7.2.117 and the
explicit example of naḍa with kit phak at 7.2.118
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
The suffix substitution and bha boundary at 7.1.2 and 6.4.148
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
-/

namespace Panini.Whole.VrddhiStem

open Certified
open Batch.B068 (Affix)
open Batch.B175 (vowels)
open VerbAlternation (Text Mark Site)
open Descendant (Request Form Run)

/-! ## The terminal marker and the exposed suffix

The c of cphañ has already been taken out of the initial position,
as in Whole.SuffixPitch. The two phañ bodies coincide here. Only
the final marker can influence the present operation. -/

def citation : Affix → Text
  | .«aṇ» => ['a','R'] | .«añ» => ['a','Y'] | .«iñ» => ['i','Y']
  | .«yañ» => ['y','a','Y'] | .phak => ['P','a','k'] | .«phiñ» => ['P','i','Y']
  | .«phañ» | .«cphañ» => ['P','a','Y'] | .«ḍhak» => ['Q','a','k']

def body (a : Affix) := (KinName.release (citation a)).1

def signs (a : Affix) : List Mark :=
  (KinName.release (citation a)).2.filterMap fun c =>
    match c with
    | 'Y' => some .ny | 'R' => some .nn | 'k' => some .k | _ => none

def expected : Affix → Mark
  | .«aṇ» => .nn
  | .phak | .«ḍhak» => .k
  | _ => .ny

theorem marker (a : Affix) : signs a = [expected a] := by cases a <;> decide

def expansion (a : Affix) (y : Text) : EndingChanges.Initial :=
  ⟨.otherAffix,body a,[],y⟩

def expose (a : Affix) :=
  let suggestion := KinName.expand (body a)
  if EndingChanges.initialRun (expansion a suggestion) then suggestion else body a

def Exposed (a : Affix) (y : Text) :=
  EndingChanges.InitialChange (expansion a y) ∨
    (¬ ∃ z, EndingChanges.InitialChange (expansion a z)) ∧ y = body a

theorem exposed_iff (a : Affix) (y : Text) : Exposed a y ↔ y = expose a := by
  have unique (z : Text) : EndingChanges.InitialChange (expansion a z) ↔
      EndingChanges.initialRun (expansion a (KinName.expand (body a))) = true ∧
      z = KinName.expand (body a) := by
    rw [EndingChanges.exactInitial.iff_spec]
    cases a <;> simp +decide [EndingChanges.InitialChange,expansion,body,
      citation,KinName.release,KinName.expand,EndingChanges.targets,Batch.B132.isVowel] <;> rfl
  simp only [Exposed,unique,expose]
  split <;> simp_all

/-! ## A whole occurrence, with no chance of reading the next older marker

The old form in the elision test is the marker-free body before expansion.
Its key is the source occurrence, unique within this single attachment.
An overt occurrence has its own nonempty exponent. -/

def old : Affix → Elision.Form
  | .«aṇ» | .«añ» => ⟨.a,[]⟩
  | .«iñ» => ⟨.i,[]⟩
  | .«yañ» => ⟨.y,[.a]⟩
  | .«phiñ» => ⟨.ph,[.i]⟩
  | .«ḍhak» => ⟨.«ḍh»,[.a]⟩
  | _ => ⟨.ph,[.a]⟩

theorem same_body (a : Affix) :
    (old a).sounds.map Batch.B165.letter = body a := by cases a <;> decide

def effect (k : Nat) (a : Affix) (luk : Bool) : Technical.Test :=
  ⟨⟨some (.affix k [] [],old a), if luk then [] else [(old a).sounds],
    if luk then .named .luk else .plain⟩,.suffix [k],.anga,k⟩

theorem veto (k : Nat) (a : Affix) (luk : Bool) :
    Technical.prevent (effect k a luk) = true ↔ luk = true := by
  rw [Technical.exactBlocking.iff_spec]
  cases luk
  · simp [Technical.blocked,Technical.forbidden,effect]
  · refine iff_of_true ⟨⟨⟨⟨_,rfl⟩,?_⟩,⟨[k],rfl,by simp [effect]⟩⟩,rfl,⟨.luk,rfl⟩⟩ rfl
    simp [Technical.unheard,effect]

/-! ## Locate one position in a host of arbitrary length -/

structure Focus where
  pre : Text
  trial : Char
  post : Text
  deriving DecidableEq

def Focus.word (p : Focus) := p.pre ++ p.trial :: p.post
def Focus.change (p : Focus) := p.pre ++ VerbAlternation.vrddhi p.trial ++ p.post

def seek : Text → Option Focus
  | [] => none
  | c :: xs =>
    if vowels.contains c then some ⟨[],c,xs⟩
    else (seek xs).map fun p => {p with pre := c :: p.pre}

def Fits (s : Text) (p : Focus) :=
  s = p.word ∧ (∀ c ∈ p.pre, c ∉ vowels) ∧ p.trial ∈ vowels

theorem seek_iff (s : Text) (p : Focus) : seek s = some p ↔ Fits s p := by
  constructor
  · induction s generalizing p with
    | nil => simp [seek]
    | cons c xs ih =>
      rw [seek]
      split
      · rename_i h
        rintro e
        obtain rfl := Option.some.inj e
        exact ⟨rfl,by simp,List.contains_iff_mem.mp h⟩
      · rename_i h
        rintro e
        obtain ⟨q,t,rfl⟩ := Option.map_eq_some.mp e
        obtain ⟨u,v,w⟩ := ih q t
        exact ⟨congrArg (c :: ·) u,List.forall_mem_cons.mpr
          ⟨fun hc => h (List.contains_iff_mem.mpr hc),v⟩,w⟩
  · rcases p with ⟨l,c,r⟩
    change s = l ++ c :: r ∧ (∀ d ∈ l, d ∉ vowels) ∧ c ∈ vowels → _
    rintro ⟨rfl,quiet,hc⟩
    induction l with
    | nil => simp [seek,hc]
    | cons d ds ih =>
      rw [List.forall_mem_cons] at quiet
      simp [seek,quiet.1,ih quiet.2]

def Voiced (s : Text) := ∃ c ∈ s, c ∈ vowels

theorem located (s : Text) (v : Voiced s) : ∃ p, seek s = some p := by
  induction s with
  | nil => simp [Voiced] at v
  | cons c xs ih =>
    by_cases h : c ∈ vowels
    · exact ⟨⟨[],c,xs⟩,by simp [seek,h]⟩
    · have u : Voiced xs := by
        obtain ⟨d,hd,k⟩ := v
        exact ⟨d,(List.mem_cons.mp hd).resolve_left (fun e => h (e ▸ k)),k⟩
      obtain ⟨p,hp⟩ := ih u
      exact ⟨{p with pre := c :: p.pre},by simp [seek,h,hp]⟩

def probe (marks : List Mark) (e : Text) (p : Focus) (z : Text) : Site :=
  {left := p.pre, trial := p.trial, right := p.post, out := z,
   a := {cls := .taddhita,text := e,marks}}

def actual (a : Affix) (p : Focus) :=
  probe (signs a) (expose a) p p.change

def Placement (a : Affix) (e s : Text) (p : Focus) (z : Text) :=
  let q := probe [expected a] e p z
  s = p.word ∧ (VerbAlternation.Initial q ∨ VerbAlternation.Kit q)

open VerbAlternation in
theorem placement_iff (a : Affix) (e s : Text) (p : Focus) (z : Text) :
    Placement a e s p z ↔ seek s = some p ∧ z = p.change := by
  let q := probe [expected a] e p z
  have trigger : Marked q.a ∨ .k ∈ q.a.marks := by
    change Marked {cls := .taddhita,text := e,marks := [expected a]} ∨
      Mark.k ∈ [expected a]
    cases a <;> simp [Marked,expected]
  have localGrade : Initial q ∨ Kit q ↔ First q := by
    rw [← exactInitial.iff_spec,← exactKit.iff_spec,← Bool.or_eq_true]
    exact (firstHasPriority q rfl).trans (and_iff_right trigger)
  change s = p.word ∧ (Initial q ∨ Kit q) ↔ _
  rw [localGrade,First,← raiseSite_iff,seek_iff]
  simp [raiseSite,q,probe,Focus.change,Fits,and_assoc]

theorem preferred_iff (a : Affix) (p : Focus) :
    VerbAlternation.preferred (actual a p) = true ↔ seek p.word = some p := by
  have ok := placement_iff a (expose a) p.word p p.change
  rw [actual,marker]
  change (VerbAlternation.initialRun _ || VerbAlternation.kitRun _) = true ↔ _
  rw [Bool.or_eq_true,VerbAlternation.exactInitial.iff_spec,VerbAlternation.exactKit.iff_spec]
  simpa only [Placement,true_and,and_true] using ok

theorem passes (a : Affix) {s : Text} {p : Focus} (h : seek s = some p) :
    VerbAlternation.preferred (actual a p) = true := by
  rw [preferred_iff,← ((seek_iff _ _).mp h).1]
  exact h

/-! Final and penultimate licenses on a later vowel of this very host
cannot supply a second output, even if the first vowel was already strong. -/
open VerbAlternation in
theorem displaced (a : Affix) (p : Focus) :
    (lastRun (actual a p) || penultRun (actual a p)) = true ∧
      ¬ preferred (actual a p) ↔
    (Last (actual a p) ∨ Penult (actual a p)) ∧ Voiced p.pre := by
  rw [Bool.or_eq_true,exactLast.iff_spec,exactPenult.iff_spec]
  refine and_congr_right fun h => ?_
  have raised : RaisedSite (actual a p) := by
    rcases h with h | h
    · exact h.2.2
    · have t : p.trial = 'a' := h.2.1
      rw [← raiseSite_iff]
      change (vowels.contains p.trial && (p.change == p.change)) = true
      simp [t,show 'a' ∈ vowels by decide]
  have sign : Marked (actual a p).a := h.elim And.left And.left
  rw [firstHasPriority _ rfl,and_iff_right (Or.inl sign),First,and_iff_left raised]
  change (¬ ∀ c ∈ p.pre, c ∉ vowels) ↔ Voiced p.pre
  simp [Voiced]

/-! ## Continue with the two effective constituents -/

def joint (z e : Text) : StemEndings.Junction :=
  ⟨true,z.dropLast,z.getLast?.getD ' ',{exposed := e},z.dropLast⟩

def clip (z e : Text) :=
  if StemEndings.elideAI (joint z e) then z.dropLast else z

def Cut (z : Text) := z.getLast?.getD ' ' ∈ ['a','A','i','I']
def Contact (z y : Text) := (Cut z ∧ y = z.dropLast) ∨ (¬ Cut z ∧ y = z)

theorem contact_iff (z e y : Text) : Contact z y ↔ y = clip z e := by
  have test : StemEndings.elideAI (joint z e) = true ↔ Cut z := by
    rw [StemEndings.exactAI.iff_spec]
    simp [joint,Cut]
  by_cases h : Cut z <;> simp [Contact,clip,test,h]

structure Product where
  focus : Option Focus
  raised : Text
  base : Text
  ending : Text
  deriving DecidableEq

def bare (s : Text) : Product := ⟨none,s,s,[]⟩

def finish (k : Nat) (a : Affix) (luk : Bool) (s : Text) : Product :=
  if Technical.prevent (effect k a luk) then bare s else
    match seek s with
    | none => bare s
    | some p =>
      let q := actual a p
      if VerbAlternation.preferred q then
        ⟨some p,q.out,clip q.out q.a.text,q.a.text⟩
      else bare s

def Realization (a : Affix) (luk : Bool) (s : Text) (o : Product) : Prop :=
  (luk = true ∧ o = ⟨none,s,s,[]⟩) ∨
  (luk = false ∧ ∃ p z y e, Exposed a e ∧ Placement a e s p z ∧
     Contact z y ∧ o = ⟨some p,z,y,e⟩)

-- connects: Panini.Certified.Technical | Panini.Certified.VerbAlternation | finish_iff | Whole-layer luk suppresses the grade, while a retained final marker fixes one first-vowel operation on the edited host.
-- connects: Panini.Certified.EndingChanges | Panini.Certified.StemEndings | finish_iff | Pass the surviving exponent and raised base into the final-vowel deletion site.
theorem finish_iff (k : Nat) (a : Affix) (luk : Bool) (s : Text) (v : Voiced s)
    (o : Product) : Realization a luk s o ↔ o = finish k a luk s := by
  obtain ⟨p,hp⟩ := located s v
  cases luk
  · have eq : finish k a false s =
        ⟨some p,p.change,clip p.change (expose a),expose a⟩ := by
      simp only [finish,veto,Bool.false_eq_true,if_false,hp,passes a hp,if_true]
      rfl
    rw [eq]
    simp only [Realization,exposed_iff,placement_iff,hp,Option.some.injEq,
      Bool.false_eq_true,false_and,true_and,or_false,false_or]
    constructor
    · rintro ⟨_,_,_,_,rfl,⟨rfl,rfl⟩,u,rfl⟩
      rw [(contact_iff _ (expose a) _).mp u]
    · rintro rfl
      exact ⟨_,_,_,_,rfl,⟨rfl,rfl⟩,(contact_iff _ _ _).mpr rfl,rfl⟩
  · simp [finish,veto,Realization,bare]

theorem no_ghost (k : Nat) (a : Affix) (luk : Bool) (s : Text) (v : Voiced s) :
    ((finish k a luk s).focus = none ↔ luk = true) ∧
    ((finish k a luk s).ending = [] ↔ luk = true) := by
  have real := (finish_iff k a luk s v _).mpr rfl
  rcases real with ⟨b,e⟩ | ⟨b,_,_,_,t,ex,_,_,e⟩
  · rw [e,b]
    simp
  · have ne : expose a ≠ [] := by cases a <;> decide
    rw [e,b]
    simp [(exposed_iff a t).mp ex,ne]

/-! ## Compose with the complete winning history

The analyst chooses only the phoneme segmentation of an IAST key. Even
the history of a *lost* layer remains in the derivation trace. -/

structure Input where
  request : Request
  spelling : String → Text

def Reads (x : Input) (b : String) :=
  String.mk (x.spelling b) ∈ Grammar.Phonemes.iastToSLP b ∧
    Voiced (x.spelling b)

def Ready (x : Input) :=
  ∀ a, Descendant.Wins x.request a → Reads x a.1

def Domain (x : Input) := FamilyNames.Eligible x.request.family ∧ Ready x

def readable (x : Input) (a : Form) :=
  let s := x.spelling a.1
  Grammar.Phonemes.slpToIAST? (String.mk s) == some a.1 && s.any vowels.contains

def valid (x : Input) :=
  Descendant.authorized x.request.family &&
    (Descendant.select x.request).all (readable x)

theorem valid_iff (x : Input) : valid x ↔ Domain x := by
  simp only [valid,Domain,Descendant.authorized_iff,Bool.and_eq_true,List.all_eq_true,
    Descendant.selected,readable,beq_iff_eq,List.any_eq_true,List.contains_iff_mem]
  refine and_congr_right fun e => ?_
  simp only [e,true_and,Ready,Reads,Grammar.Phonemes.conversions_agree,Voiced]

def History (x : Input) (r : Run) :=
  Descendant.Wins x.request r.1.1 ∧ r.1.2.1 = Descendant.put x.request r.1.1 ∧
  Descendant.Permitted r.1.2.1 r.1.2.2 ∧ r.2 = Descendant.word r.1.2.1 r.1.2.2

theorem history_iff (x : Input) (r : Run) :
    r ∈ Descendant.grammar.run x.request ↔
      FamilyNames.Eligible x.request.family ∧ History x r := by
  rcases r with ⟨⟨a,m,b⟩,w⟩
  exact Descendant.derivation x.request a m b w

theorem supplied {x : Input} {r : Run} (d : Domain x) (h : History x r) :
    Reads x r.2.base := by
  rw [h.2.2.2,h.2.1]
  exact d.2 _ h.1

def output (x : Input) (r : Run) :=
  finish r.2.source r.1.1.2 r.1.2.2 (x.spelling r.2.base)

def run (x : Input) : List (Run × Product) :=
  if valid x then (Descendant.grammar.run x.request).map (fun r => (r,output x r))
  else []

def Derives (x : Input) (r : Run) (o : Product) :=
  Domain x ∧ History x r ∧ Realization r.1.1.2 r.1.2.2 (x.spelling r.2.base) o

-- connects: Panini.Whole.Descendant | Panini.Certified.VerbAlternation | sound_complete | All and only the permitted fates of the winning edited bases reach the corresponding marked grade or unchanged host.
theorem sound_complete (x : Input) (r : Run) (o : Product) :
    (r,o) ∈ run x ↔ Derives x r o := by
  by_cases d : Domain x
  · rw [run,if_pos ((valid_iff _).mpr d),List.mem_map]
    constructor
    · rintro ⟨t,mem,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have h := ((history_iff x t).mp mem).2
      exact ⟨d,h,(finish_iff t.2.source _ _ _ (supplied d h).2 _).mpr rfl⟩
    · rintro ⟨_,h,u⟩
      exact ⟨r,(history_iff x r).mpr ⟨d.1,h⟩,
        Prod.ext rfl ((finish_iff r.2.source _ _ _ (supplied d h).2 _).mp u).symm⟩
  · simp [run,valid_iff,d,Derives]

theorem continues (x : Input) (d : Domain x) (r : Run)
    (h : r ∈ Descendant.grammar.run x.request) : (r,output x r) ∈ run x := by
  rw [run,if_pos ((valid_iff _).mpr d)]
  exact List.mem_map_of_mem h

/- Test any rival split of the same edited host in a completed live
derivation. A locally eligible final or penultimate position wins only
when no vowel precedes it. This also covers a vacuous strengthening. -/
open VerbAlternation in
-- connects: Panini.Whole.Descendant | Panini.Certified.VerbAlternation | competing_locus | Decide every final or penultimate claim on the surviving award by the preceding sounds of the actual edited base.
theorem competing_locus {x : Input} {r : Run} {o : Product} (path : (r,o) ∈ run x)
    (live : r.1.2.2 = false) (p : Focus) (host : x.spelling r.2.base = p.word)
    (offer : (lastRun (actual r.1.1.2 p) || penultRun (actual r.1.1.2 p)) = true) :
    o.focus ≠ some p ↔ Voiced p.pre := by
  have rival := displaced r.1.1.2 p
  have grant := offer
  rw [Bool.or_eq_true,exactLast.iff_spec,exactPenult.iff_spec] at grant
  rw [and_iff_right offer,and_iff_right grant,preferred_iff] at rival
  have h := ((sound_complete x _ _).mp path).2.2
  rw [live,host] at h
  rcases h with ⟨bad,_⟩ | ⟨_,f,z,_,e,_,t,_,rfl⟩
  · contradiction
  · rw [((placement_iff _ _ _ _ _).mp t).1] at rival
    exact rival

theorem progress (x : Input) : Domain x ↔ ∃ r o, Derives x r o := by
  constructor
  · intro d
    obtain ⟨a,w⟩ := Descendant.progress x.request d.1
    obtain ⟨b,y,r⟩ := Descendant.survives ((Descendant.selected x.request a).mpr ⟨d.1,w⟩)
    exact ⟨_,_,(sound_complete x _ _).mp (continues x d _ r)⟩
  · rintro ⟨_,_,d,_⟩
    exact d

def grammar : Pass Input Run Product := ⟨Domain,Derives,run,sound_complete,progress⟩

theorem productive (x : Input) : grammar.outputs x ≠ [] ↔ Domain x := by
  rw [← show grammar.accepts x ↔ Domain x from Iff.rfl,grammar.productive]
  simp [Pass.outputs]

/-- On a valid input, the bound is exact. Descendant tests at most six
rank forms and four name forms with one fallback, then at most two fates
per winner. This continuation uses structural scans and one output per
history. In particular no cutoff can suppress a second pronunciation. -/
theorem bound (x : Input) : (run x).length ≤ (Descendant.grammar.run x.request).length ∧
    (Domain x → (run x).length = (Descendant.grammar.run x.request).length) := by
  by_cases h : Domain x <;> simp [run,valid_iff,h]

/-! Characterize when a *single* award supports both a blocked base
and a first-vowel operation, independently of the execution order. -/

def Twin (x : Input) (a : Form) :=
  (∃ o, (Descendant.record x.request a true,o) ∈ run x ∧
    o.focus = none ∧ o.ending = []) ∧
  (∃ o, (Descendant.record x.request a false,o) ∈ run x ∧
    o.focus ≠ none ∧ o.ending ≠ [])

-- connects: Panini.Whole.Descendant | Panini.Certified.Technical | twin_iff | The very same young phak has both a suppressed operation and a live grade exactly on the specified lineages before the prospective vowel.
theorem twin_iff (x : Input) (a : Form) :
    Twin x a ↔ Ready x ∧ FamilyNames.Descent x.request.family.toFrame ∧
      Descendant.Young x.request ∧ Descendant.Patronymic x.request ∧
      Descendant.VowelAhead x.request ∧ a = (x.request.family.stem,.phak) := by
  rw [← Descendant.both_iff]
  constructor
  · rintro ⟨⟨_,l,_⟩,⟨_,r,_⟩⟩
    obtain ⟨d,u,_⟩ := (sound_complete x _ _).mp l
    obtain ⟨_,v,_⟩ := (sound_complete x _ _).mp r
    exact ⟨d.2,(history_iff x _).mpr ⟨d.1,u⟩,(history_iff x _).mpr ⟨d.1,v⟩⟩
  · rintro ⟨ready,left,right⟩
    have h := (history_iff x (Descendant.record x.request a true)).mp left
    have d : Domain x := ⟨h.1,ready⟩
    have v : Voiced (x.spelling a.1) := (ready _ h.2.1).2
    have both (b : Bool) := no_ghost x.request.family.source a.2 b _ v
    exact ⟨⟨_,continues x d _ left,(both true).1.mpr rfl,(both true).2.mpr rfl⟩,
      ⟨_,continues x d _ right,mt (both false).1.mp (by decide),
        mt (both false).2.mp (by decide)⟩⟩

/-! ## Controls on the assembled outputs -/

def stems (x : Input) : List String :=
  (grammar.outputs x).map fun o => String.mk (o.base ++ o.ending)

private def name (key sounds : String) (g : FamilyNames.Grade := .gotra)
    (clan : FamilyNames.Clan := .other) : Input :=
  ⟨{family := {stem := key,grade := g,clan}},fun _ => sounds.toList⟩

private def child : Input :=
  ⟨{family := {stem := "dākṣi",grade := .young,history := [⟨.gotra,.known .«iñ»⟩]},
    meaningRule := 43120,onset := some .i},fun _ => "dAkzi".toList⟩

theorem working :
    stems (name "droṇa" "droRa") = ["drORAyana","drORi"] ∧
    stems (name "naḍa" "naqa") = ["nAqAyana"] ∧
    stems (name "naḍa" "naqa" .immediate) = ["nAqi"] ∧
    stems (name "śalaṅku" "SalaNka" .gotra .kausika) = ["SAlaNkAyana"] ∧
    stems (name "śalaṅku" "SalaNku" .gotra .kausika) = [] := by decide

theorem luk_controls :
    stems child = ["dAkzi","dAkzAyana"] ∧
    (grammar.outputs child).map (fun o => o.focus.isSome) = [false,true] ∧
    stems {child with request.onset := some .k} = ["dAkzAyana"] ∧
    stems {child with request.family.governor := 7} = [] := by decide

private def laterA : Focus := ⟨"Saradv".toList,'a',['t']⟩
private def lastA : Focus := ⟨"droR".toList,'a',[]⟩

open VerbAlternation in
theorem rival_controls :
    stems (name "śaradvat" "Saradvat" .gotra .vatsa) = ["SAradvata"] ∧
    penultRun (actual .«añ» laterA) ∧ ¬ preferred (actual .«añ» laterA) ∧
    lastRun (actual .«iñ» lastA) ∧ ¬ preferred (actual .«iñ» lastA) ∧
    "SaradvAta" ∉ stems (name "śaradvat" "Saradvat" .gotra .vatsa) := by
  decide

end Panini.Whole.VrddhiStem
