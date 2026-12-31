import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Derivation.Markers
import Panini.Grammar.Phonemes
import Panini.Certified.KrtFormation
import Panini.Certified.VerbAlternation
import Panini.Certified.ClusterChanges

/-!
# Which anīyar derivatives transmit the r of pra or pari?

One non-Vedic preverb candidate, one simple root, ordinary kṛtya
denotation, connected speech. The input supplies lexical identity,
the predicate node, its valency in the intended use, the interpretation
of the particle and its links. Assume no rival karmapravacanīya sense,
no upapada, no independent suffix prescription, no derived root,
no other trigger or external veto. Only the anīyar arm of the general
grant is projected. Its ordinary ārdhadhātuka status is fixed, with
no acquired grade-blocking marker. The output is the unaccented
IAST stem before inflection. Valency is checked against the requested
role, not inferred from the root. Empty output rejects this analysis.

Kāśikā on preverb status, the suffix and its ordinary roles
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
Kāśikā on guṇa and transmission across a mixed interval
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
Kāśikā and Nyāsa on the postvocalic n itself and on the ic condition,
with the anīya contrast in Tattvabodhinī. Use the project numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.34.htm
The gam and vep prohibitions are applied to this suffix by the general
kṛt wording. The examples below are predictions at that interface.
-/

namespace Panini.Whole.CompoundN

open Certified Batch Derivation Integration
open B008 (oral)
open ClusterChanges (lit Letter)

inductive Root where
  | vap | kup | gam | vep | pac
  deriving DecidableEq

inductive Preverb where
  | pra | pari
  deriving DecidableEq

def spell (xs : List Sound) := Nasal.spell (xs.map B163.Phone.listed)

def front : Preverb → List Sound
  | .pra => [.p]
  | .pari => [.p,.a]

def back : Preverb → Sound
  | .pra => .a
  | .pari => .i

def word (p : Preverb) := spell (front p ++ [.r,back p])

def onset : Root → Sound
  | .vap | .vep => .v
  | .kup => .k
  | .gam => .g
  | .pac => .p

def medial : Root → Sound
  | .kup => .u
  | .vep => .e
  | _ => .a

def coda : Root → Sound
  | .gam => .m
  | .pac => .c
  | _ => .p

def bare (r : Root) := [onset r,medial r,coda r]
def key (r : Root) := spell (bare r)

structure Input where
  root : Root
  pre : Preverb
  transitive : Bool
  role : KrtFormation.Role
  node : Nat
  links : List Nat
  reference : Particles.Reference := .nonSubstantial

def token (x : Input) : Stack.Token :=
  {word := word x.pre,related := x.links,reference := x.reference}

def action (x : Input) : Particles.Action :=
  {node := x.node,root := .other (key x.root),motion := x.root == .gam}

def Attached (x : Input) := x.reference = .nonSubstantial ∧ x.node ∈ x.links
def Reading (x : Input) :=
  (x.transitive = true ∧ x.role = .object) ∨ (x.transitive = false ∧ x.role = .action)
def Domain (x : Input) := Attached x ∧ Reading x

theorem preverb_iff (x : Input) :
    Stack.marked (action x) (token x) = true ↔ Attached x := by
  have h : word x.pre ∈ B015.pradi := by cases x.pre <;> decide
  simp [Stack.marked_iff,Stack.Member,token,action,h,Attached]

/-! ## From the licensed chain to the audible root and suffix -/

def citation : List B008.Phone :=
  [oral .a,.c (.stop .dental .nasal),oral .ii,.c .y,oral .a,.c .r]

def parsed := Markers.parse (.affix false false) citation
def body := Markers.audible parsed

def audible : List B008.Phone :=
  [oral .a,.c (.stop .dental .nasal),oral .ii,.c .y,oral .a]

theorem account :
    Markers.source parsed = citation ∧ Markers.spell citation = "anīyar" ∧
    body = audible ∧ Markers.deleted parsed = [.c .r] :=
  ⟨(Markers.accounting _ _).1,rfl,rfl,rfl⟩

def query (x : Input) : KrtFormation.Query :=
  let a : KrtFormation.Input :=
    {key := key x.root, preverbs := [(token x).word],transitive := x.transitive}
  ⟨a,KrtFormation.assemble a x.role (Markers.spell citation)⟩

theorem grant_iff (x : Input) :
    KrtFormation.run KrtFormation.general (query x) = true ↔ Reading x := by
  rw [KrtFormation.exactGeneral.iff_spec]
  simp [KrtFormation.Regular,KrtFormation.Parses,query,KrtFormation.assemble,
    account.2.1,Reading]

/-- The same residue that supplies the nasal also fills the suffix
slot of the grade query. Its only long vowel is ī. -/
def gradeTrial (r : Root) : VerbAlternation.Site :=
  {left := [B165.letter (onset r)], trial := B165.letter (medial r),
   right := [B165.letter (coda r)],
   a := {cls := .ardha,
         text := (Markers.spell body).toList.map (fun c => if c = 'ī' then 'I' else c)},
   out := [onset r,Sound.o,coda r].map B165.letter}

def grade (r : Root) :=
  if VerbAlternation.internalRun (gradeTrial r) then [onset r,Sound.o,coda r]
  else bare r

def host : Root → List Sound
  | .vap => [.v,.a,.p]
  | .kup => [.k,.o,.p]
  | .gam => [.g,.a,.m]
  | .vep => [.v,.e,.p]
  | .pac => [.p,.a,.c]

theorem grade_iff (r : Root) :
    VerbAlternation.internalRun (gradeTrial r) = true ↔ r = .kup := by
  rw [VerbAlternation.exactInternal.iff_spec]
  cases r
  case kup =>
    refine ⟨fun _ => rfl,fun _ => ⟨?_,.inl ?_,?_⟩⟩
    · exact ⟨.inr rfl,by decide,by decide,by decide,by decide⟩
    · exact ⟨.inr (.inl rfl),'p',by decide,rfl⟩
    · exact ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  all_goals
    constructor
    · rintro ⟨_,⟨h,_⟩ | ⟨h,_⟩,_⟩ <;> exact absurd h (by decide)
    · intro h
      cases h

theorem graded (r : Root) : grade r = host r := by
  simp only [grade,grade_iff]
  cases r <;> rfl

/-- The dependent fields preserve both the assignment-time root and
the actual later material. Neither a spurious grade nor an unrelated n
can be passed to the second stage. The sole governing index can now be
renumbered to zero after the link check. -/
structure Contact where
  pre : Preverb
  root : Root
  current : List Sound
  tail : List B008.Phone
  gradedRoot : current = host root
  residue : tail = audible

def prepare (x : Input) : Contact :=
  ⟨x.pre,x.root,grade x.root,body,graded _,account.2.2.1⟩

def beginRun (x : Input) :=
  if Stack.marked (action x) (token x) && KrtFormation.run KrtFormation.general (query x)
  then [((query x).y,prepare x)] else []

def Introduced (x : Input) (t : KrtFormation.Output) (c : Contact) :=
  Domain x ∧ t = ⟨.give,x.role,[.preverb (word x.pre),.base (key x.root) none,
    .affix "anīyar"]⟩ ∧ c.pre = x.pre ∧ c.root = x.root

theorem contact_eq (x : Input) (c : Contact) :
    c = prepare x ↔ c.pre = x.pre ∧ c.root = x.root := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases c with ⟨p,r,_,_,rfl,rfl⟩
    rintro ⟨e,f⟩
    change p = x.pre at e
    change r = x.root at f
    subst p r
    have eq (a : Preverb) (b : Root) :
        (⟨a,b,host b,audible,rfl,rfl⟩ : Contact) =
          ⟨a,b,grade b,body,graded _,account.2.2.1⟩ := by
      cases b <;> rfl
    exact eq _ _

-- connects: Panini.Whole.PrefixStack | Panini.Certified.KrtFormation | begin_iff | The linked prādi occurrence supplies the preverb of the marked chain for this role.
-- connects: Panini.Certified.KrtFormation | Panini.Derivation.Markers | begin_iff | The anīyar citation on the granted chain supplies the actual residue carried to the nasal site.
theorem begin_iff (x : Input) (t : KrtFormation.Output) (c : Contact) :
    (t,c) ∈ beginRun x ↔ Introduced x t c := by
  rw [beginRun,List.mem_ite_nil_right,Bool.and_eq_true,preverb_iff,grant_iff,
    List.mem_singleton,Prod.mk.injEq,contact_eq]
  rfl

def introduce : Pass Input KrtFormation.Output Contact where
  accepts := Domain
  allows := Introduced
  run := beginRun
  checked := begin_iff
  progress x := by
    constructor
    · intro h
      exact ⟨(query x).y,prepare x,h,rfl,rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! ## Check the gap on the graded form, and ic on the original one -/

def segment : B008.Phone → Letter
  | .v .a _ false => lit .a
  | .c (.stop .dental .nasal) => lit .n
  | _ => .other

inductive Place where
  | dental | retroflex
  deriving DecidableEq

def nasal : Place → Sound
  | .dental => .n
  | .retroflex => .«ṇ»

def interval (c : Contact) :=
  lit (back c.pre) :: (c.current.map lit ++ (c.tail.take 1).map segment)

def site (c : Contact) (p : Place) : ClusterChanges.Verbal :=
  let path := ClusterChanges.propose (lit .r) (interval c) (nasal p)
  {w := {path with target := (c.tail[1]?.map segment).getD .other},
   source := .upasarga 0,node := 0,verb := key c.root,locus := .krt,
   krtBase := (bare c.root).map lit}

theorem grant (c : Contact) :
    ClusterChanges.primary (site c .retroflex) = true ↔ c.root ≠ .pac := by
  rw [ClusterChanges.exactPrimary.iff_spec,ClusterChanges.PrimarySpec,
    ClusterChanges.Prefix,← ClusterChanges.sound_iff,← ClusterChanges.krt_iff,
    ClusterChanges.Changes]
  rcases c with ⟨p,r,_,_,rfl,rfl⟩
  cases p <;> cases r <;> decide +kernel

theorem variant (c : Contact) :
    ClusterChanges.consonantStart (site c .dental) = true ↔
      c.root = .kup ∨ c.root = .vep := by
  rw [ClusterChanges.exactPenultimate.iff_spec,ClusterChanges.ConsonantStartSpec,
    ClusterChanges.Prefix,← ClusterChanges.sound_iff,← ClusterChanges.krt_iff,
    ← ClusterChanges.initial_hal,← ClusterChanges.penult_iff,
    ClusterChanges.EitherForm,ClusterChanges.Keeps,ClusterChanges.Changes]
  rcases c with ⟨p,r,_,_,rfl,rfl⟩
  cases p <;> cases r <;> decide +kernel

theorem veto (c : Contact) :
    ClusterChanges.sevenRoots (site c .dental) = true ↔
      c.root = .gam ∨ c.root = .vep := by
  rw [ClusterChanges.exactSeven.iff_spec,ClusterChanges.SevenSpec,
    ClusterChanges.Prefix,← ClusterChanges.sound_iff,← ClusterChanges.krt_iff,
    ClusterChanges.Keeps]
  rcases c with ⟨p,r,_,_,rfl,rfl⟩
  cases p <;> cases r <;> decide +kernel

def choices (c : Contact) : List Place :=
  if ClusterChanges.sevenRoots (site c .dental) then [.dental]
  else if ClusterChanges.consonantStart (site c .dental) then [.dental,.retroflex]
  else if ClusterChanges.primary (site c .retroflex) then [.retroflex]
  else [.dental]

def Admitted (r : Root) : Place → Prop
  | .dental => r ≠ .vap
  | .retroflex => r = .vap ∨ r = .kup

theorem choices_iff (c : Contact) (p : Place) :
    p ∈ choices c ↔ Admitted c.root p := by
  simp only [choices,veto,variant,grant]
  cases c.root <;> cases p <;> simp [Admitted]

theorem priority (c : Contact) (h : c.root = .vep) :
    ClusterChanges.primary (site c .retroflex) = true ∧
    ClusterChanges.consonantStart (site c .dental) = true ∧
    choices c = [.dental] := by
  simp [choices,veto,grant,variant,h]

/-- Restore the material before r and after the selected nasal around
the full output span of the clause. -/
def render : Letter → String
  | .plain p => Nasal.iast (Grammar.Phonemes.from126 p)
  | _ => ""

def write (c : Contact) (p : Place) :=
  spell (front c.pre) ++ String.join ((site c p).w.out.map render) ++
    Markers.spell (c.tail.drop 2)

def ending : Place → String
  | .dental => "anīya"
  | .retroflex => "aṇīya"

def expected (a : Preverb) (r : Root) (p : Place) :=
  word a ++ spell (host r) ++ ending p

theorem writes (c : Contact) (p : Place) :
    write c p = expected c.pre c.root p := by
  rcases c with ⟨a,r,_,_,rfl,rfl⟩
  cases a <;> cases r <;> cases p <;> rfl

def finish (c : Contact) := (choices c).map fun p => (p,write c p)

def realize : Pass Contact Place String where
  accepts _ := True
  allows c p s := Admitted c.root p ∧ s = expected c.pre c.root p
  run := finish
  checked c p s := by
    rw [finish,List.mem_map]
    constructor
    · rintro ⟨a,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(choices_iff ..).mp h,writes ..⟩
    · rintro ⟨h,rfl⟩
      exact ⟨p,(choices_iff ..).mpr h,by rw [writes]⟩
  progress c := by
    constructor
    · intro _
      by_cases e : c.root = .vap
      · exact ⟨.retroflex,_,.inl e,rfl⟩
      · exact ⟨.dental,_,e,rfl⟩
    · exact fun _ => trivial

def grammar := introduce.chain realize (fun _ _ _ _ => trivial)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.ClusterChanges | path_iff | The actual graded gap and the earlier penultimate feed different tests before the lexical veto resolves the options.
theorem path_iff (x : Input) (t : KrtFormation.Output) (c : Contact) (p : Place)
    (s : String) :
    ((t,c,p),s) ∈ grammar.run x ↔
      Introduced x t c ∧ Admitted x.root p ∧ s = expected x.pre x.root p := by
  rw [grammar.checked]
  change Introduced x t c ∧ _ ↔ _
  apply and_congr_right
  rintro ⟨_,_,a,b⟩
  change Admitted c.root p ∧ s = expected c.pre c.root p ↔ _
  rw [a,b]

theorem continues {x : Input} {t : KrtFormation.Output} {c : Contact}
    (h : (t,c) ∈ beginRun x) :
    ∃ p s, ((t,c,p),s) ∈ grammar.run x :=
  introduce.continues realize (fun _ _ _ _ => trivial) h

theorem progress (x : Input) : Domain x ↔ ∃ path s, (path,s) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

def Heard (x : Input) (s : String) :=
  Domain x ∧ ((x.root ≠ .vap ∧ s = expected x.pre x.root .dental) ∨
    ((x.root = .vap ∨ x.root = .kup) ∧ s = expected x.pre x.root .retroflex))

-- connects: Panini.Whole.PrefixStack | Panini.Certified.ClusterChanges | surface_iff | Preverb membership and predicate linkage constrain the licensed stem even when the lexical veto leaves n unchanged.
theorem surface_iff (x : Input) (s : String) :
    s ∈ grammar.outputs x ↔ Heard x s := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨t,c,p⟩,h⟩
    obtain ⟨i,a,w⟩ := (path_iff x t c p s).mp ((grammar.checked ..).mpr h)
    refine ⟨i.1,?_⟩
    cases p
    · exact .inl ⟨a,w⟩
    · exact .inr ⟨a,w⟩
  · rintro ⟨d,h⟩
    have i : Introduced x (query x).y (prepare x) := ⟨d,rfl,rfl,rfl⟩
    rcases h with h | h
    · exact ⟨(_,_,Place.dental),(grammar.checked ..).mp
        ((path_iff ..).mpr ⟨i,h⟩)⟩
    · exact ⟨(_,_,Place.retroflex),(grammar.checked ..).mp
        ((path_iff ..).mpr ⟨i,h⟩)⟩

/-- Two acyclic passes. The only unbounded input scan is over the
finite list of links. Even the two overlapping permissions for vep
cannot multiply paths. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  change (((beginRun x).map Prod.snd).flatMap realize.outputs).length ≤ 2
  rw [beginRun]
  split
  · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    change (((finish (prepare x)).map Prod.snd).length ≤ 2)
    rw [List.length_map,finish,List.length_map,choices]
    split
    · decide
    split
    · decide
    split <;> decide
  · decide

def sample : Input :=
  {root := .vap,pre := .pra,transitive := true,role := .object,node := 3,links := [1,3]}

theorem witness :
    (((query sample).y,prepare sample,Place.retroflex),"pravapaṇīya") ∈ grammar.run sample ∧
    grammar.outputs sample = ["pravapaṇīya"] := by
  constructor
  · rw [path_iff]
    exact ⟨⟨⟨⟨rfl,by decide⟩,.inl ⟨rfl,rfl⟩⟩,rfl,rfl,rfl⟩,.inl rfl,rfl⟩
  · decide +kernel

theorem contrasts :
    grammar.outputs {sample with root := .kup,transitive := false,role := .action} =
      ["prakopanīya","prakopaṇīya"] ∧
    grammar.outputs {sample with root := .vep,transitive := false,role := .action} =
      ["pravepanīya"] ∧
    grammar.outputs {sample with root := .gam,pre := .pari} = ["parigamanīya"] ∧
    grammar.outputs {sample with root := .pac} = ["prapacanīya"] := by
  decide +kernel

theorem controls :
    grammar.outputs {sample with role := .agent} = [] ∧
    grammar.outputs {sample with transitive := false} = [] ∧
    grammar.outputs {sample with links := [1,4]} = [] ∧
    grammar.outputs {sample with reference := .substance} = [] := by
  decide +kernel

end Panini.Whole.CompoundN
