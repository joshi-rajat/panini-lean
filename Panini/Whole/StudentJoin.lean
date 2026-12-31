import Panini.Whole.EndingVeto
import Panini.Certified.CompoundSuffixes
import Panini.Certified.FirstMembers
import Panini.Certified.Sandhi

/-!
# Lexical alternative in 6.3.97–98: from an ap compound to its joined stem

A formed binary bahuvrīhi is supplied, before samāsānta or internal sandhi.
We follow the Nyāsa on dvi and anu, and restrict the lexical inventory to
the six vowel-final first members below. The keys of this fragment agree
in SLP1 and IAST. The two other water nouns test lexical identity.
The ordinary class excludes laudatory su. The only regional contrast here
is on anu. The input does not give the suffix, replacement, or junction.

* Kāśikā and Nyāsa on 5.4.74 supply internal a even for a bahuvrīhi.
  We reuse the individual proposal and veto machinery of EndingVeto,
  without invoking the later tatpuruṣa-only scheduler.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.74.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.69.htm
* Bālamanoramā on 6.3.97 requires that the samāsānta actually survive,
  illustrating the failure with laudatory su. For pra we use the
  Kāśikā's anavarṇa qualification as in Certified.FirstMembers, hence
  prāpa only. We omit the competing optional treatment. On anu the
  regional ū is present even before coalescence.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.97.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.98.htm
* Ordinary saṃhitā. Nyāsa on 6.1.77 limits the glide by the more specific
  long replacement in 6.1.101. No pluta, protected hiatus or accent.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm

The result is a stem, including bare svap before inflection. No claim
about compound licensing, samāpa, consonant-final first members, other
prādi, the school examples in Worthy, or other rules of 6.3.84–100.
-/

namespace Panini.Whole.StudentJoin

open Certified CompoundsFinal

inductive First where
  | dvi | ni | vi | anu | pra | su
  deriving DecidableEq

inductive Water where
  | ap | udaka | jala
  deriving DecidableEq

inductive Meaning where
  | ordinary | region | praise
  deriving DecidableEq

structure Request where
  first : First
  meaning : Meaning := .ordinary
  water : Water := .ap
  kind : Kind := .bahu

def First.key : First → String
  | .dvi => "dvi" | .ni => "ni" | .vi => "vi"
  | .anu => "anu" | .pra => "pra" | .su => "su"

def Water.key : Water → String
  | .ap => "ap" | .udaka => "udaka" | .jala => "jala"

def context (x : Request) : Samasanta.Input :=
  { f := {kind := x.kind, left := x.first.key, right := x.water.key}
    attitude := if x.meaning == .praise then .praise else .other }

def Reading (x : Request) : Prop :=
  match x.meaning with
  | .ordinary => x.first ≠ .su
  | .region => x.first = .anu
  | .praise => x.first = .su

def Eligible (x : Request) :=
  x.kind = .bahu ∧ Reading x ∧ x.water = .ap

def selected (x : Request) : Bool :=
  x.kind == .bahu &&
    (match x.meaning with
      | .ordinary => x.first != .su
      | .region => x.first == .anu
      | .praise => x.first == .su) &&
    CompoundSuffixes.five ⟨(context x).f,attach (context x).f .a,.other⟩

theorem selected_iff (x : Request) : selected x = true ↔ Eligible x := by
  have a : Ends ⟨(context x).f,attach (context x).f .a⟩ .a :=
    (CompoundSuffixes.extension_iff ..).mp rfl
  rw [selected,Bool.and_eq_true,Bool.and_eq_true,
    CompoundSuffixes.exactFive.iff_spec,CompoundSuffixes.fiveSpec,and_iff_left a]
  cases h : x.water <;> cases k : x.meaning <;>
    simp [Eligible,Reading,context,Water.key,h,k,and_assoc]

private theorem veto_iff (x : Request) (h : Eligible x) :
    Samasanta.stopped (context x) .five = true ↔ x.meaning = .praise := by
  rw [Samasanta.blocked]
  have r := h.2.1
  cases k : x.meaning <;> cases l : x.first <;>
    simp [Reading,k,l] at r <;>
    simp [Samasanta.Blocked,Samasanta.PraiseBlock,Samasanta.KimBlock,
      CompoundSuffixes.NegativeTat,context,First.key,k,l]

/-! The next test reads the suffix from the actual list of pieces.
Deleting a proposed suffix changes the vowel site as well as the tail. -/

inductive Initial where
  | a | ii | uu
  deriving DecidableEq

structure Site where
  first : First
  initial : Initial
  suffixed : Bool
  deriving DecidableEq

def question (x : Request) (out : String) : FirstMembers.Water :=
  { f := {left := x.first.key, site := .member .bahuvrihi, right := x.water.key}
    locality := x.meaning == .region
    out }

def prepare (x : Request) (r : Result) : Site :=
  let hasA := r.items.getLast? == some (.suffix .a)
  let change := if hasA then
      if FirstMembers.waterU (question x "ūp") then Initial.uu
      else if FirstMembers.waterI (question x "īp") then Initial.ii
      else Initial.a
    else Initial.a
  ⟨x.first,change,hasA⟩

private theorem u_iff (x : Request) (h : x.water = .ap) :
    FirstMembers.waterU (question x "ūp") = true ↔
      x.first = .anu ∧ x.meaning = .region := by
  rw [FirstMembers.exactWaterU.iff_spec]
  cases k : x.first <;>
    simp [FirstMembers.WaterU,FirstMembers.Ap,FirstMembers.Inside,
      question,h,k,Water.key,First.key]

private theorem i_iff (x : Request) (h : x.water = .ap) :
    FirstMembers.waterI (question x "īp") = true ↔
      x.first ≠ .pra ∧ (x.first = .anu → x.meaning ≠ .region) := by
  rw [FirstMembers.exactWaterI.iff_spec]
  cases k : x.first <;>
    simp [FirstMembers.WaterI,FirstMembers.Ap,FirstMembers.Inside,
      question,h,k,Water.key,First.key]

abbrev Record := Samasanta.Path × Result

def arrange (x : Request) : List (Record × Site) :=
  if selected x then
    let i := context x
    let p := if Samasanta.stopped i .five then Samasanta.Path.suppress else .append
    let r := Samasanta.result i .five p
    if Samasanta.readout i .five p r then [((p,r),prepare x r)] else []
  else []

/-- Predictions from the reading and lexical category, independent of the
piece-list search, proposal, veto tests and the two substitution tests. -/
def record (x : Request) : Record :=
  if x.meaning = .praise then (.suppress,bare (context x).f)
  else (.append,attach (context x).f .a)

def site (x : Request) : Site :=
  match x.meaning with
  | .praise => ⟨x.first,.a,false⟩
  | .region => ⟨x.first,.uu,true⟩
  | .ordinary => ⟨x.first,if x.first = .pra then .a else .ii,true⟩

private theorem prepare_eligible (x : Request) (h : Eligible x) :
    prepare x (record x).2 = site x := by
  have r := h.2.1
  have a : (attach (context x).f .a).items.getLast? = some (.suffix .a) := rfl
  have b : (bare (context x).f).items.getLast? = some (.member x.water.key) := rfl
  cases k : x.meaning
  · by_cases p : x.first = .pra <;>
      simp [prepare,record,site,k,a,u_iff x h.2.2,i_iff x h.2.2,p]
  · have f : x.first = .anu := by simpa [Reading,k] using r
    simp [prepare,record,site,k,a,u_iff x h.2.2,f]
  · simp [prepare,record,site,k,b]

-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.FirstMembers | arrange_eligible | The retained or withdrawn a determines whether the second member can undergo either water substitution.
theorem arrange_eligible (x : Request) (h : Eligible x) :
    arrange x = [(record x,site x)] := by
  have ok (p : Samasanta.Path) :
      Samasanta.readout (context x) .five p (Samasanta.result (context x) .five p) = true :=
    (Samasanta.reads ..).mpr ((Samasanta.formation ..).mp rfl)
  rw [arrange,if_pos ((selected_iff x).mpr h),← prepare_eligible x h]
  by_cases p : x.meaning = .praise
  · simp only [veto_iff x h,p,if_true,ok,record]
    rfl
  · simp only [veto_iff x h,p,if_false,ok,if_true,record]
    rfl

def opening : Pass Request Record Site where
  accepts := Eligible
  allows x t z := Eligible x ∧ t = record x ∧ z = site x
  run := arrange
  checked := by
    intro x t z
    by_cases h : Eligible x
    · simp [arrange_eligible x h,h]
    · simp [arrange,selected_iff,h]
  progress := by intro x; simp

/-! The user cannot pick the junction rule. Test the single long vowel
first, and test the two-position glide only if contraction failed.
The second pass also works on independent sites with i or u as the
preceding vowel. An a before ī or ū needs a different pass for guṇa. -/

inductive Final where
  | a | i | u
  deriving DecidableEq

def First.last : First → Final
  | .dvi | .ni | .vi => .i
  | .anu | .su => .u
  | .pra => .a

def First.front (f : First) := f.key.dropRight 1

open Sandhi (basic aa ii uu Letter)

def Final.phone : Final → Letter
  | .a => basic .a | .i => basic .i | .u => basic .u

def Final.long : Final → Letter
  | .a => aa | .i => ii | .u => uu

def Initial.phone : Initial → Letter
  | .a => basic .a | .ii => Sandhi.ii | .uu => Sandhi.uu

def Final.glide : Final → Letter
  | .i => basic .y | .u => basic .v | .a => basic .a

def merge (l : Final) (r : Initial) :=
  Sandhi.homogeneous ⟨l.phone,r.phone,true,[l.long]⟩

def slide (l : Final) (r : Initial) :=
  Sandhi.beforeVowel Sandhi.yan ⟨l.phone,r.phone,true,[l.glide,r.phone]⟩

def Alike (l : Final) (r : Initial) :=
  (l = .a ∧ r = .a) ∨ (l = .i ∧ r = .ii) ∨ (l = .u ∧ r = .uu)

theorem merge_iff (l : Final) (r : Initial) :
    merge l r = true ↔ Alike l r := by
  rw [merge,Sandhi.exactHomogeneous.iff_spec]
  cases l <;> cases r <;>
    simp [Sandhi.Homogeneous,Sandhi.Family,Final.phone,Initial.phone,
      Final.long,Alike,basic,aa,ii,uu,Sandhi.Letter.base,Batch.B126.Phone.radical]

theorem slide_iff (l : Final) (r : Initial) :
    slide l r = true ↔ l ≠ .a := by
  rw [slide,Sandhi.exactGlide.iff_spec]
  have vowel : Sandhi.Ac r.phone := by
    cases r
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
  cases l <;>
    simp [Sandhi.BeforeVowel,vowel,Sandhi.MapsTo,Sandhi.yanRows,
      Final.phone,Final.glide,basic,Sandhi.Letter.base,Batch.B126.Phone.radical]

inductive Move where
  | contraction | glide
  deriving DecidableEq

def nucleus (l : Final) (r : Initial) : Move → String
  | .contraction => match l with | .a => "ā" | .i => "ī" | .u => "ū"
  | .glide =>
    (if l = .i then "y" else "v") ++
    (match r with | .a => "a" | .ii => "ī" | .uu => "ū")

def spell (z : Site) (m : Move) :=
  z.first.front ++ nucleus z.first.last z.initial m ++
  (if z.suffixed then "pa" else "p")

def join (z : Site) : List (Move × String) :=
  if merge z.first.last z.initial then [(.contraction,spell z .contraction)]
  else if slide z.first.last z.initial then [(.glide,spell z .glide)]
  else []

def Available (z : Site) := z.first.last ≠ .a ∨ z.initial = .a

def Resolves (z : Site) (m : Move) (s : String) :=
  ((Alike z.first.last z.initial ∧ m = .contraction) ∨
   (z.first.last ≠ .a ∧ ¬Alike z.first.last z.initial ∧ m = .glide)) ∧
  s = spell z m

theorem join_iff (z : Site) (m : Move) (s : String) :
    (m,s) ∈ join z ↔ Resolves z m s := by
  by_cases h : Alike z.first.last z.initial
  · cases m <;> simp [join,merge_iff,h,Resolves]
  · simp only [join,merge_iff,h,if_false,slide_iff,Resolves]
    by_cases k : z.first.last = .a <;> cases m <;> simp [k]

def finish : Pass Site Move String where
  accepts := Available
  allows := Resolves
  run := join
  checked := join_iff
  progress := by
    intro z
    constructor
    · intro h
      by_cases same : Alike z.first.last z.initial
      · exact ⟨.contraction,_,Or.inl ⟨same,rfl⟩,rfl⟩
      · have ne : z.first.last ≠ .a := by
          intro e
          exact same (Or.inl ⟨e,h.resolve_left (fun ne => ne e)⟩)
        exact ⟨.glide,_,Or.inr ⟨ne,same,rfl⟩,rfl⟩
    · rintro ⟨m,s,h,_⟩
      rcases h with ⟨same,_⟩ | ⟨ne,_⟩
      · rcases same with ⟨_,a⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · exact Or.inr a
        · simp [Available,e]
        · simp [Available,e]
      · exact Or.inl ne

theorem handoff : opening.Feeds finish := by
  rintro x _ z ⟨h,_,rfl⟩
  change Available (site x)
  have k := h.2.1
  cases m : x.meaning <;> cases f : x.first <;>
    simp [Reading,m,f] at k <;> simp [site,Available,m,f,First.last]

def pipeline := opening.chain finish handoff

def derive (x : Request) := pipeline.outputs x

theorem progress (x : Request) : Eligible x ↔ pipeline.run x ≠ [] :=
  pipeline.productive x

theorem continues {x : Request} {t : Record} {z : Site} (h : (t,z) ∈ arrange x) :
    ∃ m s, ((t,z,m),s) ∈ pipeline.run x :=
  opening.continues finish handoff h

/-- Fixed proposal, one readout and at most two tests at each junction.
Both passes terminate on finite data, and even the *history* list has
at most one entry. There is no resubmission of a changed stem. -/
theorem bound (x : Request) : (pipeline.run x).length ≤ 1 := by
  have one (z : Site) : (join z).length ≤ 1 := by
    unfold join
    split
    · simp
    · split <;> simp
  change ((arrange x).flatMap (fun (t,z) =>
    (join z).map fun (m,s) => ((t,z,m),s))).length ≤ 1
  by_cases h : Eligible x
  · simpa [arrange_eligible x h] using one (site x)
  · simp [arrange,selected_iff,h]

-- connects: Panini.Certified.FirstMembers | Panini.Certified.Sandhi | path_iff | Resolve contraction against the glide on the post-substitution initial, with a complete record of the preceding samāsānta.
theorem path_iff (x : Request) (t : Record) (z : Site) (m : Move) (s : String) :
    ((t,z,m),s) ∈ pipeline.run x ↔
      (Eligible x ∧ t = record x ∧ z = site x) ∧ Resolves z m s :=
  pipeline.checked x (t,z,m) s

/-- A glide may pass its own local test and still lose. On an actual
licensed site of that kind, contraction wins precisely for savarṇa. -/
theorem glide_survives {x : Request} {t : Record} {z : Site}
    (a : (t,z) ∈ arrange x) (g : slide z.first.last z.initial = true) :
    (∃ s, ((t,z,Move.glide),s) ∈ pipeline.run x) ↔ ¬Alike z.first.last z.initial := by
  have first : Eligible x ∧ t = record x ∧ z = site x := (opening.checked x t z).mp a
  simp only [path_iff,and_iff_right first]
  simp [Resolves,(slide_iff ..).mp g]

theorem joined_iff (x : Request) (s : String) :
    s ∈ derive x ↔ Eligible x ∧ ∃ m, Resolves (site x) m s := by
  rw [derive,pipeline.realizes]
  constructor
  · rintro ⟨⟨t,z,m⟩,⟨h,_,e⟩,r⟩
    exact ⟨h,m,e ▸ r⟩
  · rintro ⟨h,m,r⟩
    exact ⟨(record x,site x,m),⟨h,rfl,rfl⟩,r⟩

/-- Observable independent criterion. Neither the suffix nor a sandhi
derivation is part of the evidence that a reading has this spelling. -/
def Attested (x : Request) (s : String) :=
  x.kind = .bahu ∧ x.water = .ap ∧
  ((x.meaning = .ordinary ∧
    ((x.first = .dvi ∧ s = "dvīpa") ∨ (x.first = .vi ∧ s = "vīpa") ∨
     (x.first = .ni ∧ s = "nīpa") ∨ (x.first = .anu ∧ s = "anvīpa") ∨
     (x.first = .pra ∧ s = "prāpa"))) ∨
   (x.meaning = .region ∧ x.first = .anu ∧ s = "anūpa") ∨
   (x.meaning = .praise ∧ x.first = .su ∧ s = "svap"))

private theorem resolution (z : Site) (s : String) :
    (∃ m, Resolves z m s) ↔
      (Alike z.first.last z.initial ∧ s = spell z .contraction) ∨
      (z.first.last ≠ .a ∧ ¬Alike z.first.last z.initial ∧ s = spell z .glide) := by
  simp [Resolves,or_and_right,and_assoc,exists_or]

-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.Sandhi | complete | Characterize the joined stems by lexical analysis and meaning alone, including consonant-final svap after the veto.
theorem complete (x : Request) (s : String) : s ∈ derive x ↔ Attested x s := by
  rw [joined_iff,resolution]
  cases m : x.meaning <;> cases f : x.first <;>
    simp [Eligible,Attested,Reading,site,Alike,m,f,First.last,and_assoc] <;>
      intro _ _ <;> rfl

theorem regional_witness :
    ((record {first := .anu,meaning := .region},⟨.anu,.uu,true⟩,.contraction),"anūpa")
      ∈ pipeline.run {first := .anu,meaning := .region} := by
  rw [path_iff]
  exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩,Or.inl ⟨Or.inr (Or.inr ⟨rfl,rfl⟩),rfl⟩,rfl⟩

example : slide .u .uu = true ∧ merge .u .uu = true := by decide
example : derive {first := .anu} = ["anvīpa"] := by decide
example : derive {first := .anu,meaning := .region} = ["anūpa"] := by decide
example : "anvūpa" ∉ derive {first := .anu,meaning := .region} := by decide
example : "anūpa" ∉ derive {first := .anu} := by decide
example : derive {first := .dvi} = ["dvīpa"] := by decide
example : derive {first := .dvi,water := .udaka} = [] := by decide
example : derive {first := .dvi,kind := .dvigu} = [] := by decide
example : derive {first := .pra} = ["prāpa"] := by decide
example : derive {first := .su,meaning := .praise} = ["svap"] := by decide
example : "svīpa" ∉ derive {first := .su,meaning := .praise} := by decide
example : derive {first := .vi,meaning := .region} = [] := by decide

end Panini.Whole.StudentJoin
