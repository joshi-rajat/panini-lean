import Panini.Whole.Pass
import Panini.Whole.Visibility
import Panini.Certified.FurtherPitch
import Panini.Certified.AccentRemainders
import Panini.Certified.Sandhi
import Panini.Integration.Nasal
import Panini.Batch.B165

/-!
# One deleted n, two earlier readings in compounds with arma

The Kāśikā on 8.2.2 cites pañcārma and daśārma for the failure of
initial udātta and explicitly allows earlier vowel fusion to see n-loss.
We compare two consultations of the same licensed 8.2.7 edit. The
6.2.90 pitch rule reads the old edge. The 6.1.101 sound rule reads
the new edge. The control removes only the purpose of the first
consultation. It changes neither the lexical identity nor the sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.91.htm

Scope is a supplied nominal compound analysis, bare first member in
short a or an, followed by arma, at a pada boundary in saṃhitā. Use the
shared representatives without extra long vowels in the first member.
The IAST spelling of the first stem identifies its lexeme. Assume no
homonymous key, special stem change, carried ṅi, vocative or other
competing pitch rule. The day stem is outside the deletion window.
No proof of compound formation, lexical existence, inflection or
recitation. The return is an SLP1 compound stem with primary accents.
The two vowels joined here are both low, so one low slot disappears.

The pass has fixed depth. All traversals are structural on finite
sound or accent lists. Each input produces at most one record.
-/

namespace Panini.Whole.EarlyPitch

open Certified Batch
open B132 (Pattern Tone nuclei acute)
open ConsonantChoice (PlaceInText nLopa tripadi)

structure Input where
  pre : List Sound
  nasal : Bool
  kind : AccentRemainders.Built := .elsewhere
  pada : Bool := true
  joined : Bool := true

def edge (i : Input) := i.pre ++ [.a]
def original (i : Input) := if i.nasal then edge i ++ [.n] else edge i
def key (i : Input) := Integration.Nasal.spell ((original i).map B163.Phone.listed)
def width (i : Input) := (i.pre.map B165.letter |>.filter B132.isVowel).length
def base (i : Input) := String.mk ((original i).map B165.letter ++ ['a','r','m','a'])

def Compound (i : Input) :=
  i.kind = .nityaHeading ∨ i.kind = .elsewhere

def Boundary (i : Input) :=
  i.pada = true ∧ (i.nasal = true → key i ≠ "ahan")

def Domain (i : Input) := Boundary i ∧ Compound i ∧ i.joined = true

/-- The extra vowel of the first member is its edge a. The two
exceptions inherited from 89 are distinct from the veto at 91. -/
def Candidate (i : Input) :=
  (width i = 1 ∨ width i = 2) ∧ key i ≠ "mahat" ∧ key i ≠ "nava"

def Veto (i : Input) :=
  key i ∈ ["bhūta","adhika","saṃjīva","madra","aśman","madrāśma","kajjala"]

def Eligible (i : Input) := Candidate i ∧ ¬ Veto i
def Initial (i : Input) := i.nasal = false ∧ Eligible i

/-- Check an actual nominal deletion, including the competing retention
test. No edit is invented for underlying a. -/
def proposal (i : Input) : WordEndings.Nominal :=
  let xs := (edge i).map B126.Phone.p
  {front := xs, pada := i.pada, day := key i == "ahan", out := xs}

def license (i : Input) :=
  let q := proposal i
  if i.nasal then WordEndings.dropN q &&
    !WordEndings.preserveN {q with out := q.front ++ [q.last]}
  else i.pada

theorem license_iff (i : Input) : license i = true ↔ Boundary i := by
  cases n : i.nasal <;>
    simp [license,n,Boundary,WordEndings.exactDropN.iff_spec,
      WordEndings.DropNSpec,WordEndings.FinalN,proposal]
  intro _ _
  rw [← Bool.not_eq_true,WordEndings.exactPreserveN.iff_spec]
  simp [WordEndings.PreserveNSpec]

def pitchAddress : PlaceInText := ⟨Catalog.ordinal ⟨6,2,90⟩,by decide⟩
def jointAddress : PlaceInText := ⟨Catalog.ordinal ⟨6,1,101⟩,by decide⟩
def accent : Visibility.Client := {observer := pitchAddress, acts := [.pitch]}
def plain (p : PlaceInText) : Visibility.Client := {observer := p}

/-- Called on the successful branch of license. -/
def consult (i : Input) (c : Visibility.Client) : List Sound :=
  if i.nasal then (Visibility.read (Visibility.loss (edge i)) c).2 else edge i

theorem pitch_reads (i : Input) : consult i accent = original i := by
  have earlier : pitchAddress < nLopa := by decide
  have start : tripadi ≤ nLopa := by decide
  have h : Visibility.Hidden (Visibility.loss (edge i)) accent := by
    simp [Visibility.Hidden,Visibility.loss,Visibility.Consults,accent,earlier,start]
  unfold consult
  rw [Visibility.before _ _ h]
  rfl

theorem plain_reads (i : Input) (p : PlaceInText) : consult i (plain p) = edge i := by
  have h : ¬ Visibility.Hidden (Visibility.loss (edge i)) (plain p) := by
    simp [Visibility.Hidden,Visibility.loss,Visibility.Consults,plain]
  unfold consult
  rw [Visibility.after _ _ h]
  simp [Visibility.loss]

/-- Both clients read one and the same actual stretch. -/
-- connects: Panini.Certified.WordEndings | Panini.Whole.Visibility | two_views | An accepted deletion supplies distinct old and new edges to the two earlier clients.
theorem two_views (i : Input) (h : Boundary i) (n : i.nasal = true) :
    WordEndings.DropNSpec (proposal i) ∧
    consult i accent = i.pre ++ [.a,.n] ∧
    consult i (plain jointAddress) = i.pre ++ [.a] := by
  have a := (license_iff i).mpr h
  simp only [license,n,if_true,Bool.and_eq_true,WordEndings.exactDropN.iff_spec] at a
  exact ⟨a.1,by simp [pitch_reads,original,edge,n],plain_reads ..⟩

def background (i : Input) : AccentRemainders.Samasa :=
  ⟨⟨{base := base i},acute (width i + 2) 0⟩,i.kind,"arma",[]⟩

theorem count_original (i : Input) : nuclei (base i) = width i + 3 := by
  cases n : i.nasal <;>
    simp [nuclei,base,width,original,edge,n,List.filter_append] <;> rfl

theorem background_iff (i : Input) :
    AccentRemainders.compound (background i) = true ↔ Compound i := by
  rw [AccentRemainders.exactCompound.iff_spec]
  change (Compound i ∧ nuclei (base i) ≠ 0 ∧
    AccentBases.Peak (background i).q (nuclei (base i) - 1)) ↔ _
  rw [count_original]
  refine and_iff_left ?_
  refine ⟨by omega,?_⟩
  change width i + 3 - 1 < nuclei (base i) + 0 ∧
    acute (width i + 2) 0 = acute (width i + 3 - 1)
      (nuclei (base i) + 0 - (width i + 3 - 1) - 1)
  rw [count_original]
  exact ⟨by omega,by congr 1 <;> omega⟩

def dim : CompoundPitch.Beat := ⟨.low,.low⟩

def scope (i : Input) : CompoundPitch.Boundary :=
  {x := ⟨key i,dim,List.replicate (width i) dim⟩,
   y := ⟨"arma",dim,[⟨.low,.high⟩]⟩}

def context (i : Input) (xs : List Sound) : FurtherPitch.Info :=
  {b := scope i, lastPhone := if xs.getLast? == some .a then .a else .consonant}

def front (i : Input) := CompoundPitch.score (scope i) .initial

def promote (i : Input) (xs : List Sound) :=
  let b := context i xs
  FurtherPitch.propose FurtherPitch.arma .initial ⟨b,front i⟩ &&
    !FurtherPitch.restore ⟨b,FurtherPitch.ordinary b.b⟩

theorem promote_iff (i : Input) (xs : List Sound) :
    promote i xs = true ↔ xs.getLast? = some .a ∧ Eligible i := by
  have a : FurtherPitch.Effect .initial ⟨context i xs,front i⟩ :=
    (CompoundPitch.realizes_iff ..).mpr rfl
  simp only [promote,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    FurtherPitch.exactArma.iff_spec,FurtherPitch.exactRestore.iff_spec,
    FurtherPitch.ArmaAccent,FurtherPitch.Restore,a,and_true]
  simp [FurtherPitch.Arma,FurtherPitch.ordinary_iff,context,scope,
    CompoundPitch.Member.all,Eligible,Candidate,Veto,and_assoc]

def convert : CompoundPitch.Pitch → Tone
  | .low => .low
  | .high => .udatta
  | .svarita => .svarita

theorem initial_tier (i : Input) :
    (front i).map convert = acute 0 (width i + 2) := by
  simp [front,CompoundPitch.score,CompoundPitch.silence,CompoundPitch.Member.all,
    scope,convert,acute,B132.lows,List.replicate_succ']

/-- Replace the default only if the special offer survives the veto. -/
def resolve (i : Input) (c : Visibility.Client) :=
  if promote i (consult i c) then (front i).map convert else (background i).q.out

-- connects: Panini.Whole.Visibility | Panini.Certified.FurtherPitch | survives_iff | Even when the new edge is a, the initial accent must pass the old edge and the lexical exclusion.
theorem survives_iff (i : Input) : promote i (consult i accent) = true ↔ Initial i := by
  rw [promote_iff,pitch_reads]
  cases n : i.nasal <;> simp [original,edge,n,Initial]

theorem latest_iff (i : Input) :
    promote i (consult i (plain pitchAddress)) = true ↔ Eligible i := by
  simp [promote_iff,plain_reads,edge]

def sounds (i : Input) := consult i (plain jointAddress)

def junction (i : Input) : Sandhi.Window :=
  ⟨Sandhi.basic ((sounds i).getLast?.getD .n),Sandhi.basic .a,i.joined,[Sandhi.aa]⟩

-- connects: Panini.Whole.Visibility | Panini.Certified.Sandhi | fusion_iff | The earlier vowel consultation sees the exposed short a and forms ā precisely in saṃhitā.
theorem fusion_iff (i : Input) : Sandhi.homogeneous (junction i) = true ↔ i.joined = true := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  have a : (junction i).x = Sandhi.basic .a := by
    simp [junction,sounds,plain_reads,edge]
  unfold Sandhi.Homogeneous
  rw [a]
  exact ⟨fun h => h.1,fun h => ⟨h,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩⟩

def ready (i : Input) :=
  license i && (AccentRemainders.compound (background i) && Sandhi.homogeneous (junction i))

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.Sandhi | ready_iff | The ordinary contour must be licensed for the uncontracted compound and the actual new contact must admit its contraction.
theorem ready_iff (i : Input) : ready i = true ↔ Domain i := by
  simp only [ready,Bool.and_eq_true,license_iff,background_iff,fusion_iff,Domain]

def fused (i : Input) :=
  String.mk ((sounds i).dropLast.map B165.letter ++ ['A','r','m','a'])

def spelling (i : Input) :=
  String.mk (i.pre.map B165.letter ++ ['A','r','m','a'])

theorem fused_eq (i : Input) : fused i = spelling i := by
  simp [fused,sounds,plain_reads,edge,spelling]

theorem count_joined (i : Input) : nuclei (spelling i) = width i + 2 := by
  simp [nuclei,spelling,width,List.filter_append]
  rfl

def merge (i : Input) (p : Pattern) := p.eraseIdx (width i + 1)

theorem merge_initial (i : Input) :
    merge i (acute 0 (width i + 2)) = acute 0 (width i + 1) := by
  simp [merge,acute,B132.lows,List.eraseIdx_replicate]

theorem merge_final (i : Input) :
    merge i (acute (width i + 2) 0) = acute (width i + 1) 0 := by
  have h : width i + 1 < (B132.lows (width i + 2)).length := by
    simp [B132.lows]
  unfold merge acute
  rw [List.eraseIdx_append_of_lt_length h]
  simp [B132.lows,List.eraseIdx_replicate]

abbrev Result := String × Pattern

def runWith (c : Visibility.Client) (i : Input) : List (Pattern × Result) :=
  if ready i then
    let p := resolve i c
    [(p,fused i,merge i p)]
  else []

/-- Independent uncontracted and contracted tone requirements. -/
def Reading (i : Input) (p : Pattern) (o : Result) :=
  Domain i ∧ o.1 = spelling i ∧
  ((Initial i ∧ p = acute 0 (width i + 2) ∧ o.2 = acute 0 (width i + 1)) ∨
   (¬ Initial i ∧ p = acute (width i + 2) 0 ∧ o.2 = acute (width i + 1) 0))

theorem run_iff (i : Input) (p : Pattern) (o : Result) :
    (p,o) ∈ runWith accent i ↔ Reading i p o := by
  rcases o with ⟨s,t⟩
  by_cases h : Initial i <;>
    simp [runWith,ready_iff,resolve,survives_iff,h,initial_tier,background,
      merge_initial,merge_final,fused_eq,Reading,and_assoc,and_left_comm,and_comm]

theorem witnesses (i : Input) : Domain i ↔ ∃ p o, Reading i p o := by
  constructor
  · intro d
    by_cases h : Initial i
    · exact ⟨_,(spelling i,_),d,rfl,.inl ⟨h,rfl,rfl⟩⟩
    · exact ⟨_,(spelling i,_),d,rfl,.inr ⟨h,rfl,rfl⟩⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def derive : Pass Input Pattern Result where
  accepts := Domain
  allows := Reading
  run := runWith accent
  checked := run_iff
  progress := witnesses

/-- The contact itself carries no independent primary high on either side.
On the initial branch we need the lower bound on the first member's width. -/
theorem contact_low (i : Input) (p : Pattern) (o : Result) (h : (p,o) ∈ derive.run i) :
    p[width i]? = some .low ∧ p[width i + 1]? = some .low := by
  obtain ⟨_,_,(⟨initial,rfl,_⟩|⟨_,rfl,_⟩)⟩ := (run_iff i p o).mp h
  · rcases initial.2.1.1 with w|w <;> rw [w] <;> decide
  · have left : width i < (B132.lows (width i + 2)).length := by simp [B132.lows]
    have right : width i + 1 < (B132.lows (width i + 2)).length := by simp [B132.lows]
    unfold acute
    rw [List.getElem?_append_left left,List.getElem?_append_left right]
    simp [B132.lows]

def tone : Option Tone → WordEndings.Tone
  | some .low => .low
  | some .udatta => .high
  | _ => .svarita

def unionAt (i : Input) (p : Pattern) (out : WordEndings.Nucleus) : WordEndings.Union :=
  ⟨tone p[width i]?,tone p[width i + 1]?,true,true,⟨.aa,.low,false⟩,out⟩

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.WordEndings | no_mixed | Neither 8.2.5 nor 8.2.6 can introduce a competing accent on this actual contracted pair.
theorem no_mixed (i : Input) (p : Pattern) (o : Result) (h : (p,o) ∈ derive.run i)
    (out : WordEndings.Nucleus) :
    WordEndings.highUnion (unionAt i p out) = false ∧
    WordEndings.initialUnion (unionAt i p out) = false := by
  obtain ⟨l,r⟩ := contact_low i p o h
  rw [← Bool.not_eq_true,WordEndings.exactHighUnion.iff_spec,
    ← Bool.not_eq_true,WordEndings.exactInitialUnion.iff_spec]
  simp [WordEndings.HighUnionSpec,WordEndings.MixedSpec,WordEndings.InitialUnionSpec,
    unionAt,l,r,tone]

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.Sandhi | derive_iff | Exact primary pitch on the contracted stem, including the n-final inputs that keep the default final accent.
theorem derive_iff (i : Input) (o : Result) :
    o ∈ derive.outputs i ↔ Domain i ∧ o.1 = spelling i ∧
      ((Initial i ∧ o.2 = acute 0 (width i + 1)) ∨
       (¬ Initial i ∧ o.2 = acute (width i + 1) 0)) := by
  rw [Pass.realizes]
  change (∃ p, Reading i p o) ↔ _
  constructor
  · rintro ⟨_,d,s,(⟨h,_,t⟩|⟨h,_,t⟩)⟩
    · exact ⟨d,s,.inl ⟨h,t⟩⟩
    · exact ⟨d,s,.inr ⟨h,t⟩⟩
  · rintro ⟨d,s,(⟨h,t⟩|⟨h,t⟩)⟩
    · exact ⟨_,d,s,.inl ⟨h,rfl,t⟩⟩
    · exact ⟨_,d,s,.inr ⟨h,rfl,t⟩⟩

theorem progress (i : Input) : Domain i ↔ ∃ o, o ∈ derive.outputs i := by
  constructor
  · intro d
    obtain ⟨p,o,h⟩ := (witnesses i).mp d
    exact ⟨o,(derive.realizes i o).mpr ⟨p,h⟩⟩
  · rintro ⟨o,h⟩
    exact ((derive_iff i o).mp h).1

theorem bound (i : Input) : (derive.run i).length ≤ 1 := by
  change (runWith accent i).length ≤ 1
  unfold runWith
  split <;> simp

theorem aligned (i : Input) (o : Result) (h : o ∈ derive.outputs i) :
    o.2.length = nuclei o.1 ∧ o.2.count .udatta = 1 := by
  obtain ⟨_,s,(⟨_,t⟩|⟨_,t⟩)⟩ := (derive_iff i o).mp h <;>
    rw [s,t,count_joined,(B132.one_peak ..).1,(B132.one_peak ..).2.2] <;> omega

/-- The deliberately retroactive version shares all code except for
the lost pitch purpose. Compare outputs, forgetting the recorded trace. -/
def retroactive (i : Input) := (runWith (plain pitchAddress) i).map Prod.snd

theorem divergence (i : Input) :
    retroactive i ≠ derive.outputs i ↔ Domain i ∧ i.nasal = true ∧ Eligible i := by
  have diff : acute 0 (width i + 1) ≠ acute (width i + 1) 0 :=
    B132.different_sites (by omega)
  change retroactive i ≠ (runWith accent i).map Prod.snd ↔ _
  by_cases d : Domain i
  · by_cases e : Eligible i <;> cases n : i.nasal <;>
      simp [retroactive,runWith,ready_iff,d,resolve,survives_iff,latest_iff,
        Initial,e,n,initial_tier,background,merge_initial,merge_final,diff]
  · simp [retroactive,runWith,ready_iff,d]

def five : Input := ⟨[.p,.a,.«ñ»,.c],true,.elsewhere,true,true⟩
def ten : Input := {pre := [.d,.a,.«ś»],nasal := true}
def given : Input := {pre := [.d,.a,.t,.t],nasal := false}
def madra : Input := {pre := [.m,.a,.d,.r],nasal := false}
def rock : Input := {pre := [.a,.«ś»,.m],nasal := true}

theorem counterexample :
    derive.outputs five = [("paYcArma",[.low,.low,.udatta])] ∧
    retroactive five = [("paYcArma",[.udatta,.low,.low])] ∧
    ("paYcArma",[.udatta,.low,.low]) ∉ derive.outputs five ∧
    derive.outputs ten = [("daSArma",[.low,.low,.udatta])] := by decide

theorem controls :
    derive.outputs given = [("dattArma",[.udatta,.low,.low])] ∧
    derive.outputs madra = [("madrArma",[.low,.low,.udatta])] ∧
    derive.outputs rock = [("aSmArma",[.low,.low,.udatta])] ∧
    retroactive rock = derive.outputs rock ∧
    derive.outputs {five with joined := false} = [] ∧
    derive.outputs {five with pada := false} = [] ∧
    derive.outputs {given with kind := .simplex} = [] ∧
    derive.outputs {pre := [.a,.h],nasal := true} = [] := by decide

end Panini.Whole.EarlyPitch
