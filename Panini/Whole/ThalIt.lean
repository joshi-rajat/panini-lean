import Panini.Whole.Pass
import Panini.Certified.AgreementEndings
import Panini.Certified.AugmentChoices
import Panini.Certified.AccentBases

/-!
# Perfect thal, from agreement and the parallel tās to word accent

An ordinary direct liṭ reading outside the krādi list. We exclude even
homonyms of those keys. The input analysis supplies the SLP1 lexical
citation (including ad, bhvādi ṛ and vye in the senses of 7.2.66) and
the *complete* comparison list at tās after augment decisions, before
junction. A missing comparison and a mixture of bare and augmented
endings both fail the nityam test. The two teachers' readings are pooled.
The lexical requirement beats even their shared ban after short ṛ.
No Vedic 7.2.64 or other independently exceptional treatment is assumed.

Stem phonology is an interface. For each potential junction supply the
current syllabic stem, so e.g. an aṅga shortened on the seṭ branch
contributes its own vowel tier. Only the chosen branch is read. The
output retains the split, with iṭ on the suffix side. It is the independent
accent before sentence lowering, dependent svarita or further junction.
We neither derive these stems nor infer voice eligibility, lexical senses
or the comparison list from raw strings.

Kāśikā on the marked series (3.4.82), comparison, the two readings and
their lexical exceptions (7.2.35, 61–63, 65–66), and the contrast of
lulavitha with yayātha (6.1.193, 196)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.63.htm
-/

namespace Panini.Whole.ThalIt

open Certified Batch.B132
open AugmentChoices (Text)

abbrev Stem := {s : String // 0 < nuclei s}

structure Input where
  cell : AgreementEndings.Cell
  root : String
  gana : Nat
  tas : List Text
  plain : Stem
  withIt : Stem

def second : AgreementEndings.Cell := ⟨.lit,.para,.madhyama,.sg⟩
def excluded := ["kf","sf","Bf","vf","stu","dru","sru","Sru"]

def Domain (i : Input) :=
  i.cell = second ∧ i.root ≠ "" ∧ i.root ∉ excluded

def enter (i : Input) :=
  AgreementEndings.test AgreementEndings.perfect ⟨i.cell,"thal"⟩ &&
    i.root != "" && !excluded.contains i.root

theorem enter_iff (i : Input) : enter i = true ↔ Domain i := by
  have cell (c : AgreementEndings.Cell) :
      AgreementEndings.perfectSpec ⟨c,"thal"⟩ ↔ c = second := by
    rcases c with ⟨l,d,p,n⟩
    cases d <;> cases p <;> cases n <;>
      simp [AgreementEndings.perfectSpec,AgreementEndings.series,
        AgreementEndings.Cell.index,second]
  simp only [enter,Bool.and_eq_true,AgreementEndings.exactPerfectActive.iff_spec,
    cell,bne_iff_ne,Bool.not_eq_true,Domain,and_assoc]
  simp [← Bool.not_eq_true, List.contains_iff_mem]

def bare : Text := ['T','a']
def short : Text := ['i','T','a']

def ask (i : Input) (s : Text) : AugmentChoices.Query :=
  {root := i.root, gana := i.gana, onset := 'T', tail := ['a'], out := s,
   lakara := .lit, pada := .para, affix := .thal, tas := i.tas}

/-- Independent conditions on the analysis, before questions about accent. -/
def Comparison (i : Input) :=
  i.tas ≠ [] ∧ ∀ t ∈ i.tas, t = ['t','A','s']

def Shared (i : Input) :=
  Comparison i ∧ (AugmentChoices.FinalVowel i.root.toList ∨ 'a' ∈ i.root.toList)

def EndsR (i : Input) := ∃ pre, i.root.toList = pre ++ ['f']

def Obligatory (i : Input) :=
  i.root = "ad" ∨ (i.root = "f" ∧ i.gana = 1) ∨ i.root = "vye"

def Pair (i : Input) := i.root = "sfj" ∨ i.root = "dfS"

def PlainOK (i : Input) := ¬ Obligatory i ∧ (Pair i ∨ Shared i)
def ShortOK (i : Input) := Obligatory i ∨ Pair i ∨ ¬ Shared i ∨ ¬ EndsR i

def Suffix (i : Input) (s : Text) :=
  (s = bare ∧ PlainOK i) ∨ (s = short ∧ ShortOK i)

section Insertion
open AugmentChoices

/-- Probe applicability on a canonical witness *before* testing the
candidate. Otherwise a failed lexical result could fall through to
a less specific rule on that very same candidate. -/
def grant (i : Input) (s : Text) : Bool :=
  if thalRequiredRun (ask i short) then thalRequiredRun (ask i s)
  else if thalOptionRun (ask i bare) then thalOptionRun (ask i s)
  else if thalVowelRun (ask i bare) || thalARun (ask i bare) then
    thalSchoolsRun (ask i s)
  else defaultRun (ask i s)

theorem site_ok (i : Input) (s : Text) : Site (ask i s) :=
  ⟨rfl,rfl,by change Val 'T'; unfold Val; decide⟩

theorem compare_iff (i : Input) (s : Text) :
    Comparable (ask i s) ↔ Comparison i := by
  rw [Comparable, and_iff_right (site_ok i s)]
  exact (and_iff_right rfl).trans (and_iff_right rfl)

theorem shared_iff (i : Input) :
    (thalVowelRun (ask i bare) || thalARun (ask i bare)) = true ↔ Shared i := by
  rw [Bool.or_eq_true,exactThalVowel.iff_spec,exactThalA.iff_spec,
    ThalVowel, ThalA, compare_iff, Shared]
  have hb : Bare (ask i bare) := rfl
  simp only [hb,and_true,and_or_left]
  rfl

theorem schools_iff (i : Input) (s : Text) :
    thalSchoolsRun (ask i s) = true ↔
      Shared i ∧ (s = bare ∨ ¬ EndsR i ∧ s = short) := by
  rw [exactThalSchools.iff_spec,ThalSchools,compare_iff,Shared,and_assoc]
  rfl

theorem required_iff (i : Input) (s : Text) :
    thalRequiredRun (ask i s) = true ↔ Obligatory i ∧ s = short := by
  rw [exactThalRequired.iff_spec,ThalRequired,and_iff_right (site_ok i s)]
  exact (and_iff_right rfl).trans (and_iff_right rfl)

theorem pair_iff (i : Input) (s : Text) :
    thalOptionRun (ask i s) = true ↔ Pair i ∧ (s = bare ∨ s = short) := by
  rw [exactThalOption.iff_spec,ThalOption,and_iff_right (site_ok i s)]
  exact (and_iff_right rfl).trans (and_iff_right rfl)

theorem default_iff (i : Input) (s : Text) :
    defaultRun (ask i s) = true ↔ s = short := by
  rw [exactDefault.iff_spec,DefaultIt,and_iff_right (site_ok i s)]
  rfl

theorem grant_iff (i : Input) (s : Text) : grant i s = true ↔ Suffix i s := by
  unfold grant
  split
  · rename_i h
    have r := ((required_iff _ _).mp h).1
    simp [required_iff,Suffix,PlainOK,ShortOK,r]
  · rename_i h
    have r : ¬ Obligatory i := fun a => h ((required_iff _ _).mpr ⟨a,rfl⟩)
    split
    · rename_i k
      have o := ((pair_iff _ _).mp k).1
      simp [pair_iff,Suffix,PlainOK,ShortOK,r,o]
    · rename_i k
      have o : ¬ Pair i := fun a => k ((pair_iff _ _).mpr ⟨a,.inl rfl⟩)
      split
      · rename_i a
        have c := (shared_iff _).mp a
        simp [schools_iff,Suffix,PlainOK,ShortOK,r,o,c,and_comm]
      · rename_i a
        have c := mt (shared_iff _).mpr a
        simp [default_iff,Suffix,PlainOK,ShortOK,r,o,c]

end Insertion

structure Boundary where
  stem : Stem
  ending : Text

def boundary (i : Input) (s : Text) : Boundary :=
  ⟨if s.head? == some 'i' then i.withIt else i.plain,s⟩

def emit (i : Input) (s : Text) : List (Text × Boundary) :=
  if grant i s then [(s,boundary i s)] else []

def suffixes (i : Input) :=
  if enter i then emit i bare ++ emit i short else []

def Insertion (i : Input) (s : Text) (m : Boundary) :=
  Domain i ∧ Suffix i s ∧ m = boundary i s

theorem emit_iff (i : Input) (s t : Text) (m : Boundary) :
    (s,m) ∈ emit i t ↔ s = t ∧ Suffix i t ∧ m = boundary i t := by
  unfold emit
  split <;> rename_i h <;> simp [← grant_iff,h]

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.AugmentChoices | suffixes_iff | Only the liṭ active second singular reaches the thal competition, including both school readings and the overriding lexical requirement.
theorem suffixes_iff (i : Input) (s : Text) (m : Boundary) :
    (s,m) ∈ suffixes i ↔ Insertion i s m := by
  unfold suffixes Insertion
  split
  · rename_i h
    rw [List.mem_append,emit_iff,emit_iff,and_iff_right ((enter_iff _).mp h)]
    constructor
    · rintro (⟨rfl,h,k⟩ | ⟨rfl,h,k⟩) <;> exact ⟨h,k⟩
    · rintro ⟨h,k⟩
      rcases h with (⟨rfl,a⟩ | ⟨rfl,a⟩)
      · exact .inl ⟨rfl,.inl ⟨rfl,a⟩,k⟩
      · exact .inr ⟨rfl,.inr ⟨rfl,a⟩,k⟩
  · rename_i h
    simp [← enter_iff,h]

theorem has_suffix (i : Input) : PlainOK i ∨ ShortOK i := by
  by_cases r : Obligatory i
  · exact .inr (.inl r)
  by_cases c : Shared i
  · exact .inl ⟨r,.inr c⟩
  exact .inr (.inr (.inr (.inl c)))

def select : Pass Input Text Boundary where
  accepts := Domain
  allows := Insertion
  run := suffixes
  checked := suffixes_iff
  progress := by
    intro i
    constructor
    · intro h
      rcases has_suffix i with a | a
      · exact ⟨bare,_,h,.inl ⟨rfl,a⟩,rfl⟩
      · exact ⟨short,_,h,.inr ⟨rfl,a⟩,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! Each candidate pattern is computed on the vowel tier belonging to the
actual branch. The l-marker is retained for both branches. -/

def before (m : Boundary) := nuclei m.stem.val - 1

def form (m : Boundary) : AccentBases.Form :=
  {base := m.stem.val, ending := String.mk m.ending, suffix := .thal,
   markers := ['l'], itAug := m.ending.head? == some 'i', fromL := true}

def testPitch (m : Boundary) (p : Pattern) :=
  if m.ending == bare then AccentBases.litAccent ⟨form m,p⟩
  else AccentBases.thal ⟨form m,p⟩

def patterns (m : Boundary) :=
  (derive (before m) (.thal (form m).itAug)).filter (testPitch m)

/-- Zero-based numbers of low vowels on the two sides. In the seṭ
branch the initial and last stem vowel coincide on a monosyllable. -/
def SetPitch (k : Nat) (p : Pattern) :=
  p = acute (k+1) 1 ∨ p = acute (k+2) 0 ∨ p = acute 0 (k+2) ∨ p = acute k 2

def Pitch (m : Boundary) (p : Pattern) :=
  (m.ending = bare ∧ p = acute (before m) 1) ∨
  (m.ending = short ∧ SetPitch (before m) p)

theorem stem_length (m : Boundary) : nuclei m.stem.val = before m + 1 := by
  have := m.stem.property
  unfold before
  omega

theorem testPitch_iff (m : Boundary) (p : Pattern) :
    testPitch m p = true ↔ Pitch m p := by
  have n := stem_length m
  unfold testPitch
  split
  · rename_i h
    have e := beq_iff_eq.mp h
    rw [AccentBases.exactLit.iff_spec]
    simp [AccentBases.LitAccent,AccentBases.BeforeSuffix,AccentBases.Peak,
      AccentBases.size,form,Pitch,e,n,show String.mk bare = "Ta" by rfl,
      show nuclei "Ta" = 1 by rfl,show bare ≠ short by decide,
      show before m < before m + 1 + 1 by omega,
      show before m + 1 + 1 - before m - 1 = 1 by omega]
  · rename_i h
    rw [AccentBases.exactThal.iff_spec]
    by_cases e : m.ending = short
    · simp [AccentBases.Thal,AccentBases.BeforeSuffix,AccentBases.Peak,
        AccentBases.Ult,AccentBases.Initial,AccentBases.size,form,Pitch,SetPitch,e,n,
        show String.mk short = "iTa" by rfl,show nuclei "iTa" = 2 by rfl,
        show short.head? = some 'i' by rfl,show short ≠ bare by decide,
        show before m < before m + 1 + 2 by omega,
        show before m + 2 - before m - 1 = 1 by omega,
        show before m + 1 - before m - 1 = 0 by omega,
        show before m + 1 + 2 - before m - 1 = 2 by omega]
    · have miss : String.mk m.ending ≠ "iTa" := by
        intro a
        exact e (congrArg String.toList a)
      simp [AccentBases.Thal,form,Pitch,miss,e,show m.ending ≠ bare from
        fun a => h (beq_iff_eq.mpr a)]

theorem offered (m : Boundary) (p : Pattern) (h : Pitch m p) :
    p ∈ derive (before m) (.thal (form m).itAug) := by
  rcases h with ⟨e,rfl⟩ | ⟨e,h⟩
  · rw [show (form m).itAug = false by simp [form,e,bare],(lit_preceding _).2.2.2]
    simp
  · rw [show (form m).itAug = true by simp [form,e,short]]
    cases k : before m with
    | zero =>
      rw [k] at h
      change p ∈ [acute 0 2,acute 1 1,acute 2 0]
      rcases h with a | a | a | a <;> simp [a]
    | succ j =>
      rw [k] at h
      rw [(thal_four j).1]
      rcases h with a | a | a | a <;> simp [a]

theorem patterns_iff (m : Boundary) (p : Pattern) : p ∈ patterns m ↔ Pitch m p := by
  rw [patterns,List.mem_filter,testPitch_iff]
  exact and_iff_right_of_imp (offered m p)

structure Word where
  stem : String
  ending : Text
  tones : Pattern
  deriving DecidableEq

def spell (m : Boundary) (p : Pattern) : Word := ⟨m.stem.val,m.ending,p⟩

def accent : Pass Boundary Pattern Word where
  accepts m := m.ending = bare ∨ m.ending = short
  allows m p w := Pitch m p ∧ w = spell m p
  run m := (patterns m).map fun p => (p,spell m p)
  checked := by
    intro m p w
    simp only [List.mem_map,patterns_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨a,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl,rfl⟩
  progress := by
    intro m
    constructor
    · rintro (e | e)
      · exact ⟨_,_,.inl ⟨e,rfl⟩,rfl⟩
      · exact ⟨_,_,.inr ⟨e,.inl rfl⟩,rfl⟩
    · rintro ⟨p,w,(⟨e,_⟩ | ⟨e,_⟩),_⟩
      · exact .inl e
      · exact .inr e

theorem feeds : select.Feeds accent := by
  rintro i s m ⟨_,h,rfl⟩
  exact h.elim (fun a => .inl a.1) (fun a => .inr a.1)

def grammar := select.chain accent feeds

def Reading (i : Input) (w : Word) :=
  Domain i ∧
    ((PlainOK i ∧ w = ⟨i.plain.val,bare,acute (nuclei i.plain.val - 1) 1⟩) ∨
     (ShortOK i ∧ w.stem = i.withIt.val ∧ w.ending = short ∧
       SetPitch (nuclei i.withIt.val - 1) w.tones))

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AccentBases | complete | The surviving thal exponent selects its own syllabic host and licenses precisely the pre-affix pitch or the seṭ alternants.
theorem complete (i : Input) (w : Word) : w ∈ grammar.outputs i ↔ Reading i w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨s,m,p⟩,first,last⟩
    change Domain i ∧ Suffix i s ∧ m = boundary i s at first
    change Pitch m p ∧ w = spell m p at last
    obtain ⟨d,h,rfl⟩ := first
    obtain ⟨a,rfl⟩ := last
    refine ⟨d,?_⟩
    rcases h with ⟨rfl,x⟩ | ⟨rfl,x⟩
    · have y := a.resolve_right (fun b => (show bare ≠ short by decide) b.1)
      rw [y.2]
      exact .inl ⟨x,rfl⟩
    · have y := a.resolve_left (fun b => (show short ≠ bare by decide) b.1)
      exact .inr ⟨x,rfl,rfl,y.2⟩
  · rintro ⟨d,(⟨x,rfl⟩ | ⟨x,u,v,y⟩)⟩
    · exact ⟨⟨bare,boundary i bare,acute (nuclei i.plain.val - 1) 1⟩,
        ⟨d,.inl ⟨rfl,x⟩,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
    · rcases w with ⟨stem,ending,p⟩
      change stem = _ at u
      change ending = _ at v
      subst stem ending
      exact ⟨⟨short,boundary i short,p⟩,⟨d,.inr ⟨rfl,x⟩,rfl⟩,
        .inr ⟨rfl,y⟩,rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ w, w ∈ grammar.outputs i := by
  constructor
  · intro h
    obtain ⟨t,w,a⟩ := (grammar.progress i).mp h
    exact ⟨w,(grammar.realizes i w).mpr ⟨t,a⟩⟩
  · rintro ⟨w,h⟩
    exact ((complete i w).mp h).1

theorem survives {i : Input} {s : Text} {m : Boundary} (h : (s,m) ∈ suffixes i) :
    ∃ p w, ((s,m,p),w) ∈ grammar.run i :=
  select.continues accent feeds h

/-- Each computation inspects two affix candidates and, per admitted
candidate, a finite list of at most four tone patterns. The runs contain
no recursion beyond traversals of the supplied finite strings and lists. -/
theorem pitch_bound (m : Boundary) :
    (accent.outputs m).length ≤ if m.ending = bare then 1 else 4 := by
  change (((patterns m).map (fun p => (p,spell m p))).map Prod.snd).length ≤ _
  rw [List.length_map,List.length_map]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  split
  · rename_i e
    rw [show (form m).itAug = false by simp [form,e,bare],(lit_preceding _).2.2.2]
    simp
  · cases (form m).itAug with
    | false => rw [(lit_preceding _).2.2.2]; simp
    | true =>
      cases before m with
      | zero => decide
      | succ k => rw [(thal_four k).1]; simp

theorem bound (i : Input) : (grammar.outputs i).length ≤ 5 := by
  rw [grammar,Pass.outputs_chain]
  change (((suffixes i).map Prod.snd).flatMap accent.outputs).length ≤ 5
  have a := pitch_bound (boundary i bare)
  have b := pitch_bound (boundary i short)
  rw [if_pos (show (boundary i bare).ending = bare by rfl)] at a
  rw [if_neg (show (boundary i short).ending ≠ bare by change short ≠ bare; decide)] at b
  unfold suffixes emit
  cases enter i <;> cases grant i bare <;> cases grant i short <;>
    simp only [Bool.false_eq_true,if_false,if_true,List.nil_append,List.append_nil,
      List.cons_append,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.length_nil,List.length_append] <;> omega

private def ya : Input :=
  ⟨second,"yA",2,["tAs".toList],⟨"yayA",by decide⟩,⟨"yay",by decide⟩⟩

private def see : Input :=
  ⟨second,"dfS",1,["tAs".toList],⟨"dadraS",by decide⟩,⟨"dadarS",by decide⟩⟩

private def remember : Input :=
  ⟨second,"smf",1,["tAs".toList],⟨"sasmar",by decide⟩,⟨"sasmar",by decide⟩⟩

private def go : Input :=
  ⟨second,"f",1,["tAs".toList],⟨"Ar",by decide⟩,⟨"Ar",by decide⟩⟩

theorem examples :
    grammar.outputs ya =
      [⟨"yayA",bare,acute 1 1⟩,⟨"yay",short,acute 0 2⟩,
       ⟨"yay",short,acute 1 1⟩,⟨"yay",short,acute 2 0⟩] ∧
    (grammar.outputs see).length = 5 ∧
    grammar.outputs remember = [⟨"sasmar",bare,acute 1 1⟩] ∧
    grammar.outputs go =
      [⟨"Ar",short,acute 0 2⟩,⟨"Ar",short,acute 1 1⟩,⟨"Ar",short,acute 2 0⟩] := by
  decide

theorem controls :
    grammar.outputs {ya with cell := {second with number := .du}} = [] ∧
    grammar.outputs {ya with cell := {second with mode := .lat}} = [] ∧
    grammar.outputs {ya with root := "stu"} = [] ∧
    grant {ya with tas := []} bare = false ∧
    grant {ya with tas := ["tAs".toList,"itAs".toList]} bare = false ∧
    grant go bare = false ∧ grant remember short = false ∧
    (⟨"yayA",bare,acute 2 0⟩ : Word) ∉ grammar.outputs ya ∧
    (⟨"yayA",short,acute 1 1⟩ : Word) ∉ grammar.outputs ya := by
  decide

end Panini.Whole.ThalIt
