import Panini.RuleExact
import Panini.Catalog
import Panini.Certified.Person
import Panini.Certified.Reduplication
import Panini.Batch.B125
import Panini.Batch.B126

/-!
# Local stem changes and adjacencies in 6.1

We use the Kāśikā in the Puṣpā edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
and the Nyāsa and Bālamanoramā at Sanskrit Documents where noted below.
Where editions differ, headings are matched by wording to the pinned text.

Queries describe individual edits. Failure means that this rule does not
supply this result. It need not entail failure of a derivation. In
particular the general proposal is tested before a more specific override
unless an interaction is expressly combined. Input entries are identified
by Dhātupāṭha identity, including their history where relevant. Affix
identities and indicatory letters are morphological, including designations
assigned by other rules. The input projections (e.g. the immediate preverb)
are taken after any independently required treatment as the original.
Prosodic features irrelevant to a change are left implicit throughout.
-/

namespace Panini.Certified.LexicalChanges

section Roots
open Batch.B123
open Reduplication (paired hve hu)

/-- A doubling analysis of the host, prior to application of the change to
its root. Other includes independently licensed instances beyond the regular
trigger list. Interveners are distinct formations between hve and the
doubling trigger, not the material of the trigger itself. A prospective
causative before san or caṅ has its own treatment in 6.1.32. -/
inductive Cause where
  | lit | kvasu | yang | san | shlu | cang | otherDoubling
  deriving DecidableEq

structure HveSite where
  root : String
  cause : Option Cause
  interveners : List String
  result : Block × Block

def preCopy (q : HveSite) :=
  q.root == "hveñ" && q.cause.isSome && q.interveners.isEmpty &&
    paired (vocalise hve) == q.result

def Calls (q : HveSite) :=
  q.root = "hveñ" ∧ (∃ c, q.cause = some c) ∧ q.interveners = [] ∧
    q.result.1 = hu ∧ q.result.2 = hu

-- coverage: 6.1.33 | exactCall | Vocalise the immediate source hveñ before doubling so both copies start from hu.
-- reading: 6.1.33 | exactCall | Kāśikā takes abhyasta prospectively, with no intervening independent suffix as explained under 32 | Root identity, prospective doubling cause and interveners before it, before separate copy changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCall : RuleExact "6.1.33" preCopy Calls := by
  constructor
  · rintro ⟨r,c,i,a,b⟩
    have h : paired (vocalise hve) = (hu,hu) := rfl
    cases c <;> simp [preCopy,Calls,h,eq_comm (a := hu),and_assoc]
  · exact ⟨⟨"hveñ",some .lit,[],(hu,hu)⟩,by decide⟩
  · exact ⟨⟨"hveñ",some .san,["ṇvul","kyac"],(hu,hu)⟩,by decide⟩

/-- The rule bars a pending vocalisation at the focus. The right-hand
result can come from any section, even the same prescription just applied
farther to the right. Its provenance survives coalescence and lengthening
here, as in yūnaḥ. The supplementary grants for tri and rayi are separate. -/
inductive Cell where
  | plain (x : Phone)
  | derived (v : V)
  deriving DecidableEq

def Cell.phone : Cell → Phone
  | .plain x => x
  | .derived v => .vow v

structure Window where
  left : Text
  here : C
  right : List Cell
  result : Text

def blockRepeat (q : Window) :=
  (glideVowel q.here).isSome &&
    (match q.right.head? with | some (.derived _) => true | _ => false) &&
    q.result == q.left ++ (.con q.here :: q.right.map Cell.phone)

def NoRepeat (q : Window) :=
  (q.here = .y ∨ q.here = .v ∨ q.here = .r ∨ q.here = .l) ∧
  ∃ v rest, q.right = .derived v :: rest ∧
    q.result = q.left ++ (.con q.here :: .vow v :: rest.map Cell.phone)

-- coverage: 6.1.37 | exactNoRepeat | Retain a preceding glide immediately before an actual result of saṃprasāraṇa, preserving all neighbours.
-- reading: 6.1.37 | exactNoRepeat | Kāśikā applies the prohibition across prescriptions and after coalescence | Focus of a proposed vocalisation and phoneme provenance, including prior changes to its right | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNoRepeat : RuleExact "6.1.37" blockRepeat NoRepeat := by
  constructor
  · rintro ⟨l,focus,r,o⟩
    have h : (glideVowel focus).isSome = true ↔ focus = .y ∨ focus = .v ∨ focus = .r ∨ focus = .l := by
      cases focus <;> decide
    cases r with
    | nil => simp [blockRepeat,NoRepeat]
    | cons a xs => cases a <;> simp [blockRepeat,NoRepeat,h,Cell.phone,and_assoc]
  · exact ⟨⟨[],.v,[.derived .i,.plain (.con .dh)],[.con .v,.vow .i,.con .dh]⟩,by decide⟩
  · exact ⟨⟨[],.v,[.plain (.vow .i)],[.con .v,.vow .i]⟩,by decide⟩

/-!
For the perfect, evaluate both occurrences just after the vocalisation
stage, before simplification of the copy, ā substitution, guṇa or sandhi.
In particular 38 keeps the y of the substitute vay available to 39.
The Nyāsa distinguishes initial v in the copy under 17 from v in the
root under 16. The latter is eligible only on the kit branch.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.38.htm
-/

inductive Weave where
  | vay | original | other
  deriving DecidableEq

inductive Next where
  | lit | lyap | ni | ghan | namul | khal | ac | other
  deriving DecidableEq

structure Perfect where
  entry : Weave
  following : Next
  marks : List C
  result : Block × Block

def vay : Block := ⟨[.v],.a,[.y]⟩
def uy : Block := ⟨[],.u,[.y]⟩
def uv : Block := ⟨[],.u,[.v]⟩
def ve : Block := ⟨[.v],.e,[]⟩

def beforeV (q : Perfect) : Block × Block :=
  (vocalise vay, if q.marks.contains .k then vocalise vay else vay)

def retainY (q : Perfect) :=
  q.entry == .vay && q.following == .lit && beforeV q == q.result

def KeptY (q : Perfect) :=
  q.entry = .vay ∧ q.following = .lit ∧ q.result.1 = uy ∧
   ((C.k ∈ q.marks ∧ q.result.2 = uy) ∨ (C.k ∉ q.marks ∧ q.result.2 = vay))

-- coverage: 6.1.38 | exactKeepY | Bar vocalisation of y of the perfect substitute vay in both occurrences, computing the remaining v changes.
-- reading: 6.1.38 | exactKeepY | Kāśikā and Nyāsa on 38 with 16–17 before optional replacement by v | Original or substituted entry, immediate affix and effective markers | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKeepY : RuleExact "6.1.38" retainY KeptY := by
  constructor
  · rintro ⟨e,f,m,a,b⟩
    have h : vocalise vay = uy := rfl
    by_cases k : C.k ∈ m <;>
      simp [retainY,KeptY,beforeV,List.contains_iff_mem,h,k,and_assoc,
        eq_comm (a := uy),eq_comm (a := vay)]
  · exact ⟨⟨.vay,.lit,[],(uy,vay)⟩,by decide⟩
  · exact ⟨⟨.vay,.lit,[.k],(uy,vay)⟩,by decide⟩

def varyY (q : Perfect) :=
  let p := beforeV q
  q.entry == .vay && q.following == .lit && q.marks.contains .k &&
    [p,(p.1,{ p.2 with coda := [.v] })].contains q.result

def Alternating (q : Perfect) :=
  q.entry = .vay ∧ q.following = .lit ∧ C.k ∈ q.marks ∧
    (q.result = (uy,uy) ∨ q.result = (uy,uv))

-- coverage: 6.1.39 | exactOptionalV | Allow the root y to remain or become v in vay before kit liṭ and retain the copy.
-- reading: 6.1.39 | exactOptionalV | Kāśikā on 39 after the prohibition of 38, preparing both ūyatuḥ and ūvatuḥ | Historical substitute and effective k designation before simplification and vowel sandhi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOptionalV : RuleExact "6.1.39" varyY Alternating := by
  constructor
  · intro q
    by_cases k : C.k ∈ q.marks
    · have h : beforeV q = (uy,uy) := by simp [beforeV,List.contains_iff_mem,k]; rfl
      simp [varyY,Alternating,h,k,List.contains_iff_mem,and_assoc,uv,uy]
    · simp [varyY,Alternating,k,List.contains_iff_mem]
  · exact ⟨⟨.vay,.lit,[.k],(uy,uv)⟩,by decide⟩
  · exact ⟨⟨.vay,.lit,[],(uy,uv)⟩,by decide⟩

def retainVe (q : Perfect) :=
  q.entry == .original && q.following == .lit && paired ve == q.result

def Original (q : Perfect) :=
  q.entry = .original ∧ q.following = .lit ∧ q.result.1 = ve ∧ q.result.2 = ve

-- coverage: 6.1.40 | exactOriginal | Keep veñ in both positions of the perfect including a non-kit copy.
-- reading: 6.1.40 | exactOriginal | Kāśikā carries liṭ but drops kit and bars both root and copy changes | Original veñ in weaving, distinguished from its substitute, before 45 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOriginal : RuleExact "6.1.40" retainVe Original := by
  constructor
  · rintro ⟨e,f,m,a,b⟩
    have h : paired ve = (ve,ve) := rfl
    simp [retainVe,Original,h,eq_comm (a := ve),and_assoc]
  · exact ⟨⟨.original,.lit,[],(ve,ve)⟩,by decide⟩
  · exact ⟨⟨.vay,.lit,[.k],(ve,ve)⟩,by decide⟩


/-! With lyap, output is the root alone, before any separate ā change,
lengthening or tuk. The general bar on vyeñ and the narrower choice after
pari are separately testable prescriptions. -/

inductive Base where
  | weave | age | cover | other
  deriving DecidableEq

def jya : Block := ⟨[.j,.y],.aa,[]⟩
def vye : Block := ⟨[.v,.y],.e,[]⟩
def vi : Block := ⟨[.v],.i,[]⟩

structure Narrow where
  base : Base
  preverbs : List String
  following : Next
  proposal : Block

def stay (b : Base) (f : Next) (form : Block) (q : Narrow) :=
  (q.base,q.following,q.proposal) == (b,f,form)

def Preserved (b : Base) (f : Next) (form : Block) (q : Narrow) :=
  q.base = b ∧ q.following = f ∧ q.proposal.onset = form.onset ∧
    q.proposal.vowel = form.vowel ∧ q.proposal.coda = form.coda

private theorem stayIff (b : Base) (f : Next) (form : Block) (q : Narrow) :
    stay b f form q = true ↔ Preserved b f form q := by
  rcases q with ⟨_,_,_,⟨_,_,_⟩⟩
  cases form
  simp [stay,Preserved]

-- coverage: 6.1.41 | exactWeave | Preserve the root veñ against vocalisation before lyap.
-- reading: 6.1.41 | exactWeave | Kāśikā carries weaving veñ and the negative prescription, now with lyap | Lexeme and immediate suffix independently identified | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactWeave : RuleExact "6.1.41" (stay .weave .lyap ve) (Preserved .weave .lyap ve) := by
  exact ⟨stayIff _ _ _,⟨⟨.weave,["pra"],.lyap,ve⟩,by decide⟩,
    ⟨⟨.weave,["pra"],.lyap,vocalise ve⟩,by decide⟩⟩

-- coverage: 6.1.42 | exactAge | Preserve jyā of decline in age before lyap.
-- reading: 6.1.42 | exactAge | Kāśikā carries the same bar in the lyap environment | Lexical jyā vayo-hānau and actual following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAge : RuleExact "6.1.42" (stay .age .lyap jya) (Preserved .age .lyap jya) := by
  exact ⟨stayIff _ _ _,⟨⟨.age,["upa"],.lyap,jya⟩,by decide⟩,
    ⟨⟨.age,["upa"],.lyap,vocalise jya⟩,by decide⟩⟩

-- coverage: 6.1.43 | exactCover | Preserve covering vyeñ before lyap as the general prescription prior to 44.
-- reading: 6.1.43 | exactCover | Kāśikā general bar, whose result remains available even after pari | Lexical vyeñ saṃvaraṇe and actual following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCover : RuleExact "6.1.43" (stay .cover .lyap vye) (Preserved .cover .lyap vye) := by
  exact ⟨stayIff _ _ _,⟨⟨.cover,["pra"],.lyap,vye⟩,by decide⟩,
    ⟨⟨.cover,["pra"],.lyap,vi⟩,by decide⟩⟩

def afterPari (q : Narrow) :=
  q.preverbs.getLast? == some "pari" &&
    (stay .cover .lyap vye q || stay .cover .lyap (vocalise vye) q)

def PariForms (q : Narrow) :=
  (∃ ps, q.preverbs = ps ++ ["pari"]) ∧ q.base = .cover ∧ q.following = .lyap ∧
    (q.proposal = vye ∨ q.proposal = vi)

-- coverage: 6.1.44 | exactPari | Permit both vye and vi before lyap precisely with the nearest preverb pari.
-- reading: 6.1.44 | exactPari | Kāśikā optional bar after pari with the coalescence of 108 on the other branch | Ordered preverbs, root and affix identity, before 6.4.2 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPari : RuleExact "6.1.44" afterPari PariForms := by
  constructor
  · intro q
    have h : vocalise vye = vi := rfl
    simp [afterPari,PariForms,h,stay,List.getLast?_eq_some_iff,and_or_left]
  · exact ⟨⟨.cover,["pari"],.lyap,vi⟩,by decide⟩
  · exact ⟨⟨.cover,["pari","pra"],.lyap,vi⟩,by decide⟩

/-- Initial it is distinguished from other markers, e.g. the final ś
of eś does not block. Absence of a suffix is also an eligible context. -/
structure Suffix where
  kind : Next
  initialIt : Option C
  otherMarks : List C := []
  deriving DecidableEq

inductive Status where
  | upadesaRoot | subsequentGrade | nonroot
  deriving DecidableEq

structure FinalSite where
  origin : Status
  front : Text
  last : Phone
  suffix : Option Suffix
  result : Text

def ec (v : V) := [V.e,.o,.ai,.au].contains v
def Ec (v : V) := v = .e ∨ v = .o ∨ v = .ai ∨ v = .au

private theorem ecIff (v : V) : ec v = true ↔ Ec v := by
  simp [ec,Ec,List.contains_iff_mem]

def lexA (q : FinalSite) :=
  q.origin == .upadesaRoot &&
  (match q.last with | .con _ => false | .vow v => ec v) &&
  !(q.suffix.any fun s => s.initialIt == some .sh) &&
  q.result == q.front ++ [.vow .aa]

def FinalA (q : FinalSite) :=
  q.origin = .upadesaRoot ∧ (∃ v, q.last = .vow v ∧ Ec v) ∧
  (∀ s, q.suffix = some s → s.initialIt ≠ some .sh) ∧
  q.result = q.front ++ [.vow .aa]

-- coverage: 6.1.45 | exactFinalA | Change lexical root-final e o ai au to ā except before an affix initially marked ś, also before affix assignment.
-- reading: 6.1.45 | exactFinalA | Kāśikā takes aśiti as a prohibition at initial ś-it, before the specific override in 46 | Final sound in the upadeśa and affix position of the marker | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFinalA : RuleExact "6.1.45" lexA FinalA := by
  constructor
  · rintro ⟨d,l,x,s,o⟩
    cases x <;> cases s <;> simp [lexA,FinalA,ecIff,and_assoc]
  · exact ⟨⟨.upadesaRoot,[.con .g,.con .l],.vow .ai,none,[.con .g,.con .l,.vow .aa]⟩,by decide⟩
  · exact ⟨⟨.upadesaRoot,[],.vow .e,some ⟨.other,some .sh,[]⟩,[.vow .aa]⟩,by decide⟩

-- coverage: 6.1.46 | exactNoCoverA | Keep the root of vyeñ unchanged against 45 in liṭ, independently of treatment of the copy.
-- reading: 6.1.46 | exactNoCoverA | Kāśikā bars the ā substitution, leaving the copy to 17 and subsequent grade to later rules | Root and affix identity before separate changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNoCoverA : RuleExact "6.1.46" (stay .cover .lit vye) (Preserved .cover .lit vye) := by
  exact ⟨stayIff _ _ _,⟨⟨.cover,["sam"],.lit,vye⟩,by decide⟩,
    ⟨⟨.cover,["sam"],.lit,⟨[.v,.y],.aa,[]⟩⟩,by decide⟩⟩


/-!
For 47–49 and 52–55 we take the vowel actually reached at the
substitution step. In particular sphor → sphār targets the internal o.
Use the grammatical identity of each lexeme, not the spelling produced
by that grade. The data specify the root block alone, without preverbs,
the reduplicative copy, the suffix or later augments like puk.

For 50–51 the timing is different. The form is at upadeśa, before the
prospective grade. For 56–57 too we report the decision at the root,
before the selection of puk or ṣuk, so keeping bhī available to 7.3.40.
The ec test there uses the ordinary grade projected in isolation from
these operations. It is not a prediction of the final surface vowel.
-/

inductive Entry where
  | sphurMove | sphulMove | kriTrade | ingStudy | jiVictory
  | sidhDiv | sidhGo | miHarm | miThrow | diDecay | diFly | liDiv | liKri
  | khidDistress | gurRaise | ci | vi | bhi | smi | other
  deriving DecidableEq

inductive Use where
  | mundane | laterMerit | afterlife | pralambhana | salinikarana
  | conception | motion | fear | wonder | other
  deriving DecidableEq

structure Environment where
  entry : Entry
  suffix : Suffix
  preverbs : List String := []
  vedic : Bool := false
  meaning : Use := .other
  causer : Nat := 0
  stimulus : Nat := 0

structure Grade where
  facts : Environment
  form : Block
  out : Block

def replaceA (b : Block) : Block := {b with vowel := .aa}

def branches (b : Block) (vary : Bool) : List Block :=
  replaceA b :: if vary then [b] else []

def Realizes (b o : Block) (vary : Bool) :=
  o.onset = b.onset ∧ o.coda = b.coda ∧
    (o.vowel = .aa ∨ (vary = true ∧ o.vowel = b.vowel))

private theorem branchesIff (b o : Block) (vary : Bool) :
    (branches b vary).contains o = true ↔ Realizes b o vary := by
  cases b
  cases o
  cases vary <;> simp [branches,replaceA,List.contains_iff_mem,Realizes] <;> simp [and_or_left, and_assoc, and_left_comm, and_comm]

def gradeRun (act : Environment → Bool) (vary : Bool) (q : Grade) :=
  act q.facts && ec q.form.vowel && (branches q.form vary).contains q.out

def Graded (law : Environment → Prop) (vary : Bool) (q : Grade) :=
  law q.facts ∧ Ec q.form.vowel ∧ Realizes q.form q.out vary

private theorem gradeIff (f : Environment → Bool) (l : Environment → Prop) (v : Bool)
    (h : ∀ e, f e = true ↔ l e) (q : Grade) :
    gradeRun f v q = true ↔ Graded l v q := by
  simp only [gradeRun,Graded,Bool.and_eq_true,h,branchesIff,ecIff,and_assoc]

def motion (e : Environment) :=
  [Entry.sphurMove,.sphulMove].contains e.entry && e.suffix.kind == .ghan

def Motion (e : Environment) :=
  (e.entry = .sphurMove ∨ e.entry = .sphulMove) ∧ e.suffix.kind = .ghan

def ni : Suffix := ⟨.ni,some .nn,[.c]⟩
def ghan : Suffix := ⟨.ghan,some .gh,[.ny]⟩
def sphor : Block := ⟨[.s,.ph],.o,[.r]⟩

-- coverage: 6.1.47 | exactMotion | Replace the graded ec of either motion root sphur or sphul with ā before ghañ.
-- reading: 6.1.47 | exactMotion | Kāśikā carries ād ecaḥ, without requiring lexical ec or a specific preverb | Lexeme, graded form and affix before separate consonant changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactMotion : RuleExact "6.1.47" (gradeRun motion false) (Graded Motion false) := by
  constructor
  · apply gradeIff
    intro e
    simp [motion,Motion,List.contains_iff_mem]
  · exact ⟨⟨{entry := .sphurMove, suffix := ghan},sphor,⟨[.s,.ph],.aa,[.r]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .sphurMove, suffix := ghan},sphor,sphor⟩,by decide⟩

def triad (e : Environment) :=
  [Entry.kriTrade,.ingStudy,.jiVictory].contains e.entry && e.suffix.kind == .ni

def Triad (e : Environment) :=
  (e.entry = .kriTrade ∨ e.entry = .ingStudy ∨ e.entry = .jiVictory) ∧ e.suffix.kind = .ni

-- coverage: 6.1.48 | exactTriad | Require ā in place of graded ec in buying krīñ, studying iṅ or conquering ji before ṇi.
-- reading: 6.1.48 | exactTriad | Kāśikā takes these three lexical entries and changes the grade before puk | Entry identity, affix family and graded root block | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactTriad : RuleExact "6.1.48" (gradeRun triad false) (Graded Triad false) := by
  constructor
  · apply gradeIff
    intro e
    simp [triad,Triad,List.contains_iff_mem]
  · exact ⟨⟨{entry := .kriTrade, suffix := ni},⟨[.k,.r],.ai,[]⟩,⟨[.k,.r],.aa,[]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .jiVictory, suffix := ni},⟨[.j],.ai,[]⟩,⟨[.j],.ai,[]⟩⟩,by decide⟩

def worldly (e : Environment) :=
  e.entry == .sidhDiv && e.suffix.kind == .ni && e.meaning != .afterlife

def Worldly (e : Environment) :=
  e.entry = .sidhDiv ∧ e.suffix.kind = .ni ∧ e.meaning ≠ .afterlife

def sedh : Block := ⟨[.s],.e,[.dh]⟩
def sadh : Block := ⟨[.s],.aa,[.dh]⟩

-- coverage: 6.1.49 | exactWorldly | Change the ec of divādi sidh to ā before ṇi unless its own sense directly has an otherworldly aim.
-- reading: 6.1.49 | exactWorldly | Kāśikā excludes bhvādi motion and direct pāralaukika but includes making food for a later meritorious gift | Lexical class, purpose of the event itself, affix and graded root | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactWorldly : RuleExact "6.1.49" (gradeRun worldly false) (Graded Worldly false) := by
  constructor
  · apply gradeIff
    intro e
    simp [worldly,Worldly,and_assoc]
  · exact ⟨⟨{entry := .sidhDiv, suffix := ni, meaning := .laterMerit},sedh,sadh⟩,by decide⟩
  · exact ⟨⟨{entry := .sidhDiv, suffix := ni, meaning := .afterlife},sedh,sadh⟩,by decide⟩

example : gradeRun worldly false ⟨{entry := .sidhGo, suffix := ni},sedh,sadh⟩ = false := by decide


/-!
For 50–51 the following suffix denotes its *prospective* domain, even
where a fresh choice of suffix must be made after the edit. The ordinary
vowel is the independently projected guṇa, vṛddhi or unchanged vowel.
The alternatives for lī and the khal/ac qualification follow the
Kāśikā at 51 and the vārttikas on 48 and 50 in the Mahābhāṣya
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/6/01/ .
We read nimimīliyām literally as ni + mi, mī, and lī. The inhibition
of ā licenses no ā edit for 50. For the optional 51 we explicitly give
the surviving unchanged form in these environments.
-/
structure Prospect where
  facts : Environment
  projected : V
  out : Block

def prospect (q : Prospect) :=
  q.facts.suffix.kind == .lyap ||
    (q.facts.suffix.initialIt != some .sh && ec q.projected)

def Scope (q : Prospect) :=
  q.facts.suffix.kind = .lyap ∨ (q.facts.suffix.initialIt ≠ some .sh ∧ Ec q.projected)

private theorem prospectIff (q : Prospect) : prospect q = true ↔ Scope q := by
  simp [prospect,Scope,ecIff]

def khalAc (e : Environment) := [Next.khal,.ac].contains e.suffix.kind
def KhalAc (e : Environment) := e.suffix.kind = .khal ∨ e.suffix.kind = .ac

def mRoots (e : Environment) : Option Block :=
  match e.entry with
  | .miThrow =>
    if khalAc e && e.preverbs.getLast? == some "ni" then none else some ⟨[.m],.i,[]⟩
  | .miHarm => if khalAc e then none else some ⟨[.m],.ii,[]⟩
  | .diDecay => some ⟨[.d],.ii,[]⟩
  | _ => none

def earlyA (q : Prospect) :=
  prospect q && (mRoots q.facts).map replaceA == some q.out

def EarlyA (q : Prospect) :=
  Scope q ∧
  ((((q.facts.entry = .miThrow ∧ ¬(KhalAc q.facts ∧ q.facts.preverbs.getLast? = some "ni")) ∨
     (q.facts.entry = .miHarm ∧ ¬KhalAc q.facts)) ∧ q.out = ⟨[.m],.aa,[]⟩) ∨
    (q.facts.entry = .diDecay ∧ q.out = ⟨[.d],.aa,[]⟩))

def lyap : Suffix := ⟨.lyap,some .l,[.p]⟩
def ac : Suffix := ⟨.ac,none,[.c]⟩

-- coverage: 6.1.50 | exactEarlyA | Give mā for mīñ or ḍumiñ and dā for dīṅ in the lyap or non-śit ec domain with the khal and ac restriction.
-- reading: 6.1.50 | exactEarlyA | Kāśikā prospective change at upadeśa with the inhibition for ni-mi and mī under 51 | Lexeme, preverbs, prospective suffix and independently predicted ordinary grade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEarlyA : RuleExact "6.1.50" earlyA EarlyA := by
  constructor
  · intro q
    have h : khalAc q.facts = true ↔ KhalAc q.facts := by
      simp [khalAc,KhalAc,List.contains_iff_mem]
    simp only [earlyA,EarlyA,Bool.and_eq_true,prospectIff,beq_iff_eq]
    apply and_congr_right
    intro _
    unfold mRoots
    split <;> simp_all [replaceA,eq_comm (b := q.out)]
    all_goals simp [and_assoc,exists_and_left]
  · exact ⟨⟨{entry := .diDecay, suffix := lyap, preverbs := ["upa"]},.ii,⟨[.d],.aa,[]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .miThrow, suffix := ac, preverbs := ["ni"]},.e,⟨[.m],.aa,[]⟩⟩,by decide⟩

def li : Block := ⟨[.l],.ii,[]⟩
def la : Block := ⟨[.l],.aa,[]⟩

def uniqueA (e : Environment) :=
  e.suffix.kind == .ni && [Use.pralambhana,.salinikarana].contains e.meaning

def OnlyA (e : Environment) :=
  e.suffix.kind = .ni ∧ (e.meaning = .pralambhana ∨ e.meaning = .salinikarana)

def chooseLi (q : Prospect) :=
  [Entry.liDiv,.liKri].contains q.facts.entry && prospect q &&
    (if khalAc q.facts then [li] else branches li (!uniqueA q.facts)).contains q.out

def LiForms (q : Prospect) :=
  (q.facts.entry = .liDiv ∨ q.facts.entry = .liKri) ∧ Scope q ∧
  ((¬KhalAc q.facts ∧ q.out = la) ∨ (¬OnlyA q.facts ∧ q.out = li))

-- coverage: 6.1.51 | exactCling | Give lā or lī for both clinging roots in the inherited domains, with khal and ac retention and obligatory causative subcases.
-- reading: 6.1.51 | exactCling | Kāśikā distributed option, forcing ā with ṇi in pralambhana and śālīnīkaraṇa | Root class, prospective suffix, ordinary projected grade and verbal sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCling : RuleExact "6.1.51" chooseLi LiForms := by
  constructor
  · intro q
    have hk : khalAc q.facts = true ↔ KhalAc q.facts := by
      simp [khalAc,KhalAc,List.contains_iff_mem]
    have hu : uniqueA q.facts = true ↔ OnlyA q.facts := by
      simp [uniqueA,OnlyA,List.contains_iff_mem]
    have he : KhalAc q.facts → ¬OnlyA q.facts := by
      rintro (h|h) <;> simp [OnlyA,h]
    have ha : replaceA li = la := rfl
    by_cases k : KhalAc q.facts
    · simp [chooseLi,LiForms,prospectIff,hk,k,he k,List.contains_iff_mem,and_assoc]
    · cases u : uniqueA q.facts <;>
        simp [chooseLi,LiForms,prospectIff,hk,k,← hu,u,List.contains_iff_mem,branches,ha,and_assoc]
  · exact ⟨⟨{entry := .liKri, suffix := lyap, preverbs := ["vi"]},.ii,li⟩,by decide⟩
  · exact ⟨⟨{entry := .liDiv, suffix := ni, meaning := .pralambhana},.ai,li⟩,by decide⟩


def khid (e : Environment) := e.vedic && e.entry == .khidDistress
def Khid (e : Environment) := e.entry = .khidDistress ∧ e.vedic = true

-- coverage: 6.1.52 | exactKhid | In Vedic usage allow either ā or the actual ec of khid in distress.
-- reading: 6.1.52 | exactKhid | Kāśikā carries optionality and ec, without restricting the prescription to the illustrated perfect | Register, Dhātupāṭha entry and graded root before subsequent changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKhid : RuleExact "6.1.52" (gradeRun khid true) (Graded Khid true) := by
  constructor
  · apply gradeIff
    intro e
    simp [khid,Khid,and_comm]
  · exact ⟨⟨{entry := .khidDistress, suffix := ⟨.lit,none,[]⟩, vedic := true},
        ⟨[.kh],.e,[.d]⟩,⟨[.kh],.aa,[.d]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .khidDistress, suffix := ni},⟨[.kh],.e,[.d]⟩,⟨[.kh],.aa,[.d]⟩⟩,by decide⟩

def raised (e : Environment) :=
  e.entry == .gurRaise && e.preverbs.getLast? == some "apa" && e.suffix.kind == .namul

def Raised (e : Environment) :=
  e.entry = .gurRaise ∧ (∃ ps, e.preverbs = ps ++ ["apa"]) ∧ e.suffix.kind = .namul

def gor : Block := ⟨[.g],.o,[.r]⟩
def namul : Suffix := ⟨.namul,some .nn,[.l]⟩

-- coverage: 6.1.53 | exactRaise | Allow gor or gār with apa immediately before gurī udyamane and ṇamul after it.
-- reading: 6.1.53 | exactRaise | Kāśikā carries the option on ec for every applicable ṇamul including 3.4.22 and 3.4.53 | Preverb sequence, lexical entry and graded block with impending affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRaise : RuleExact "6.1.53" (gradeRun raised true) (Graded Raised true) := by
  constructor
  · apply gradeIff
    intro e
    simp [raised,Raised,List.getLast?_eq_some_iff,and_assoc]
  · exact ⟨⟨{entry := .gurRaise, suffix := namul, preverbs := ["apa"]},gor,gor⟩,by decide⟩
  · exact ⟨⟨{entry := .gurRaise, suffix := namul, preverbs := ["pra"]},gor,gor⟩,by decide⟩

def pairNi (e : Environment) :=
  e.suffix.kind == .ni && [Entry.ci,.sphurMove].contains e.entry

def PairNi (e : Environment) :=
  (e.entry = .ci ∨ e.entry = .sphurMove) ∧ e.suffix.kind = .ni

-- coverage: 6.1.54 | exactPairNi | Allow ā and the retained ec for ciñ and sphur before ṇi, excluding the sphul of 47.
-- reading: 6.1.54 | exactPairNi | Kāśikā continues the option but supplies a fresh suffix condition | Lexeme, ṇi class and graded root before puk or further sandhi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPairNi : RuleExact "6.1.54" (gradeRun pairNi true) (Graded PairNi true) := by
  constructor
  · apply gradeIff
    intro e
    simp [pairNi,PairNi,List.contains_iff_mem,and_comm]
  · exact ⟨⟨{entry := .sphurMove, suffix := ni},sphor,sphor⟩,by decide⟩
  · exact ⟨⟨{entry := .sphulMove, suffix := ni},⟨[.s,.ph],.o,[.l]⟩,⟨[.s,.ph],.aa,[.l]⟩⟩,by decide⟩

def conceive (e : Environment) :=
  (e.entry,e.suffix.kind,e.meaning) == (Entry.vi,Next.ni,Use.conception)

def Conceive (e : Environment) :=
  e.entry = .vi ∧ e.suffix.kind = .ni ∧ e.meaning = .conception

-- coverage: 6.1.55 | exactConceive | Permit the change of the ec of vī to ā or its retention before ṇi only for conception.
-- reading: 6.1.55 | exactConceive | Kāśikā takes prajana as garbhagrahaṇa, without requiring the example's pra | Lexical vī, sense, affix and ordinary grade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactConceive : RuleExact "6.1.55" (gradeRun conceive true) (Graded Conceive true) := by
  constructor
  · apply gradeIff
    intro e
    simp [conceive,Conceive]
  · exact ⟨⟨{entry := .vi, suffix := ni, meaning := .conception},
      ⟨[.v],.ai,[]⟩,⟨[.v],.aa,[]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .vi, suffix := ni, meaning := .motion},
      ⟨[.v],.ai,[]⟩,⟨[.v],.aa,[]⟩⟩,by decide⟩

/-- Participant indices distinguish the prayojaka from a tool he uses.
The stimulus of surprise fills the corresponding role for smiṅ. -/
def emotion (q : Prospect) (r : Entry) (u : Use) :=
  (q.facts.entry,q.facts.meaning) == (r,u) && q.facts.suffix.kind == .ni &&
    q.facts.causer == q.facts.stimulus && ec q.projected

def Direct (q : Prospect) (r : Entry) (u : Use) :=
  q.facts.entry = r ∧ q.facts.meaning = u ∧ q.facts.suffix.kind = .ni ∧
    q.facts.causer = q.facts.stimulus ∧ Ec q.projected

private theorem emotionIff (q : Prospect) (r : Entry) (u : Use) :
    emotion q r u = true ↔ Direct q r u := by
  simp [emotion,Direct,ecIff,and_assoc]

def bhi : Block := ⟨[.bh],.ii,[]⟩
def smi : Block := ⟨[.s,.m],.i,[]⟩

def frighten (q : Prospect) :=
  emotion q .bhi .fear && (branches bhi true).contains q.out

def Frighten (q : Prospect) :=
  Direct q .bhi .fear ∧ (q.out = ⟨[.bh],.aa,[]⟩ ∨ q.out = bhi)

-- coverage: 6.1.56 | exactFrighten | With ṇi and fear directly of the causer allow ā or unaltered bhī before competing augments.
-- reading: 6.1.56 | exactFrighten | Kāśikā technical hetu and immediate source of fear, distinguishing a separate instrument | Lexeme, ordinary projected ec, affix and participant identity before 7.3.40 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFrighten : RuleExact "6.1.56" frighten Frighten := by
  constructor
  · intro q
    simp [frighten,Frighten,emotionIff,branches,List.contains_iff_mem,replaceA,bhi]
  · exact ⟨⟨{entry := .bhi, suffix := ni, meaning := .fear},.ai,bhi⟩,by decide⟩
  · exact ⟨⟨{entry := .bhi, suffix := ni, meaning := .fear, stimulus := 1},
      .ai,⟨[.bh],.aa,[]⟩⟩,by decide⟩

def astonish (q : Prospect) :=
  emotion q .smi .wonder && (branches smi false).contains q.out

def Astonish (q : Prospect) := Direct q .smi .wonder ∧ q.out = ⟨[.s,.m],.aa,[]⟩

-- coverage: 6.1.57 | exactAstonish | Require smā with ṇi when the causer himself directly arouses the smiṅ reaction.
-- reading: 6.1.57 | exactAstonish | Kāśikā interprets the carried bhaya as smaya, with nityam cancelling optionality | Lexical smiṅ, sense of amazement, ordinary projected ec and causer versus stimulus | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAstonish : RuleExact "6.1.57" astonish Astonish := by
  constructor
  · intro q
    simp [astonish,Astonish,emotionIff,branches,List.contains_iff_mem,replaceA,smi]
  · exact ⟨⟨{entry := .smi, suffix := ni, meaning := .wonder},.ai,⟨[.s,.m],.aa,[]⟩⟩,by decide⟩
  · exact ⟨⟨{entry := .smi, suffix := ni, meaning := .wonder},.ai,smi⟩,by decide⟩


end Roots
open Batch.B126

/-!
For 58–59 we use arbitrary root bodies and carry the suffix family
through its actual initial, including any iṭ, after it deletion. The
augment am has m as its marker. Output is the root alone immediately
after insertion of a, still showing ṛ + a. Both rules precede yaṇ,
subsequent grade and consonant changes.
-/

inductive Attachment where
  | direct | outer
  deriving DecidableEq

structure Approach where
  level : Attachment
  suffix : Affix

def amSite (a : Approach) :=
  a.level == .direct && !a.suffix.markers.contains .k &&
    a.suffix.body.head?.any fun x => (decode .jh 14).contains x.radical

def AmSite (a : Approach) :=
  a.level = .direct ∧ Sound.k ∉ a.suffix.markers ∧
  ∃ x rest, a.suffix.body = x :: rest ∧ x.radical ∈ decode .jh 14

private theorem amSiteIff (a : Approach) :
    amSite a = true ↔ AmSite a := by
  rcases a with ⟨l,⟨f,m,s⟩⟩
  cases s <;> simp [amSite,AmSite,and_assoc]

inductive Identity where
  | srjRelease | drsSee | other
  deriving DecidableEq

structure Am where
  root : Identity
  next : Approach
  out : Form

def compulsory (q : Am) :=
  let lexical : Option (Sound × Sound) := match q.root with
    | .srjRelease => some (.s,.j)
    | .drsSee => some (.d,.«ś»)
    | .other => none
  amSite q.next && lexical.any fun p => q.out == [.p p.1,.p .«ṛ»,.p .a,.p p.2]

def Compulsory (q : Am) :=
  AmSite q.next ∧
    ((q.root = .srjRelease ∧ q.out = [.p .s,.p .«ṛ»,.p .a,.p .j]) ∨
     (q.root = .drsSee ∧ q.out = [.p .d,.p .«ṛ»,.p .a,.p .«ś»]))

def tumun : Approach := ⟨.direct,⟨.krt,[.n],[.p .t,.p .u,.p .m]⟩⟩

-- coverage: 6.1.58 | exactCompulsory | Insert a just after ṛ in sṛj or dṛś before a jhal-initial non-kit suffix on the root itself.
-- reading: 6.1.58 | exactCompulsory | Kāśikā uses the affix of that root, ruling out later nominal endings following a zero derivation | Lexeme, level of attachment and actual affix onset and markers | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCompulsory : RuleExact "6.1.58" compulsory Compulsory := by
  constructor
  · intro q
    cases h : q.root <;> simp [compulsory,Compulsory,h,amSiteIff]
  · exact ⟨⟨.drsSee,tumun,[.p .d,.p .«ṛ»,.p .a,.p .«ś»]⟩,by decide⟩
  · exact ⟨⟨.drsSee,{tumun with level := .outer},[.p .d,.p .«ṛ»,.p .a,.p .«ś»]⟩,by decide⟩

inductive Accent where
  | low | high | circumflex
  deriving DecidableEq

structure ChoiceAm where
  root : Identity
  original : Accent
  front : Form
  penult : Phone
  last : Phone
  next : Approach
  out : Form

/-- A focus on an upadhā requires two final positions. The preceding
string is unrestricted. If the final is another vowel, m-it belongs
after that vowel according to 1.1.47. -/
def insertAm (q : ChoiceAm) :=
  let first := q.front ++ [q.penult]
  if q.last.hal then first ++ [.p .a,q.last] else first ++ [q.last,.p .a]

def optionalAm (q : ChoiceAm) :=
  q.root == .other && q.original == .low && q.penult == .p .«ṛ» && amSite q.next &&
    [q.front ++ [q.penult,q.last],insertAm q].contains q.out

def FreeAm (q : ChoiceAm) :=
  q.root ≠ .srjRelease ∧ q.root ≠ .drsSee ∧ q.original = .low ∧
    q.penult = .p .«ṛ» ∧ AmSite q.next ∧
    (q.out = q.front ++ [.p .«ṛ»,q.last] ∨
     (q.last.hal = true ∧ q.out = q.front ++ [.p .«ṛ»,.p .a,q.last]) ∨
     (q.last.vowel = true ∧ q.out = q.front ++ [.p .«ṛ»,q.last,.p .a]))

private theorem vowelNotHal (x : Phone) : x.vowel = !x.hal := by
  cases x with
  | p sound => cases sound <;> decide
  | _ => decide

-- coverage: 6.1.59 | exactOptionalAm | For other roots low in upadeśa with penultimate ṛ, allow unchanged and m-it augmented forms before direct non-kit jhal.
-- reading: 6.1.59 | exactOptionalAm | Kāśikā uses original anudātta and the actual jhal onset, independent of an optional iṭ on a different branch | Root history and phonemes, attachment, effective markers and surface of this suffix branch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOptionalAm : RuleExact "6.1.59" optionalAm FreeAm := by
  constructor
  · intro q
    cases h : q.root <;> cases f : q.last.hal <;>
      simp [optionalAm,FreeAm,amSiteIff,h,vowelNotHal,f,insertAm,List.contains_iff_mem,and_assoc]
    all_goals intro _ e _; rw [e]
  · exact ⟨⟨.other,.low,[.p .t],.p .«ṛ»,.p .p,tumun,[.p .t,.p .«ṛ»,.p .a,.p .p]⟩,by decide⟩
  · exact ⟨⟨.other,.high,[.p .t],.p .«ṛ»,.p .p,tumun,[.p .t,.p .«ṛ»,.p .a,.p .p]⟩,by decide⟩

/-- Old and new dictionary lookups. Restricting to new entries would
lose the coexistence of śiras and śīrṣan emphasised by the Kāśikā. -/
structure LexiconQuery where
  register : Batch.B125.Register
  lexicon : Batch.B125.Lexicon
  gloss : String
  stem : String

def lookup (q : LexiconQuery) :=
  (Batch.B125.extendHead q.register q.lexicon q.gloss).contains q.stem

def LicensedStem (q : LexiconQuery) :=
  q.stem ∈ q.lexicon q.gloss ∨
    (q.register = .vedic ∧ q.gloss = "head" ∧ q.stem = "śīrṣan")

-- coverage: 6.1.60 | exactLexicon | Admit śīrṣan for head in the Vedic lexicon, retaining every existing entry including śiras.
-- reading: 6.1.60 | exactLexicon | Kāśikā lexical addition, with substitution only from the next rule | Input lexicon indexed by sense, register and lookup key | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLexicon : RuleExact "6.1.60" lookup LicensedStem := by
  constructor
  · intro q
    rw [lookup,List.contains_iff_mem,Batch.B125.vedic_head]
    rfl
  · exact ⟨⟨.vedic,fun _ => ["śiras"],"head","śīrṣan"⟩,by decide⟩
  · exact ⟨⟨.ordinary,fun _ => ["śiras"],"head","śīrṣan"⟩,by decide⟩


/-! The input for 61–62 is a stem with its final constituent isolated.
Interveners include the elided affix treated as present in the analysis
of hāstiśīrṣyā at 62. Markers are already separated from the pronounced
body of the taddhita. The lexical addition at 60 has no bearing on the
register here. -/

structure HeadSite where
  left : Form
  last : Form
  between : List Affix
  following : Affix
  hair : Bool
  out : Form

def immediate (q : HeadSite) :=
  q.last == shiras && q.between.isEmpty

def chooseHead (q : HeadSite) :=
  immediate q && shirasBefore q.following == shiirshan &&
  ((shiirshan :: if q.hair then [q.last] else []).map (q.left ++ ·)).contains q.out

def HeadY (q : HeadSite) :=
  q.last = shiras ∧ q.between = [] ∧ q.following.family = .taddhita ∧
  q.following.body.head? = some (.p .y) ∧
  (q.out = q.left ++ shiirshan ∨ (q.hair = true ∧ q.out = q.left ++ shiras))

def yat : Affix := ⟨.taddhita,[.t],[.p .y,.p .a]⟩
def inj : Affix := ⟨.taddhita,[.«ñ»],[.p .i]⟩

-- coverage: 6.1.61 | exactHeadY | Give śīrṣan for final śiras before a y-initial taddhita, also allowing unchanged śiras for hair.
-- reading: 6.1.61 | exactHeadY | Kāśikā substitution in both registers with the vā keśeṣu supplement | Final member, hair reference, morphological interveners and active taddhita sounds | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactHeadY : RuleExact "6.1.61" chooseHead HeadY := by
  constructor
  · intro q
    cases h : q.hair <;>
      simp [chooseHead,HeadY,immediate,h,shiras_y_iff,List.contains_iff_mem,and_assoc]
    intro k _ _ _
    rw [k]
  · exact ⟨⟨[],shiras,[],yat,true,shiras⟩,by decide⟩
  · exact ⟨⟨[],shiras,[inj],yat,false,shiirshan⟩,by decide⟩

def vowelHead (q : HeadSite) :=
  immediate q && shirasBefore q.following == shiirsha &&
    q.out == q.left ++ shirasBefore q.following

def HeadVowel (q : HeadSite) :=
  q.last = shiras ∧ q.between = [] ∧ q.following.family = .taddhita ∧
  (∃ v rest, q.following.body = v :: rest ∧ v.vowel = true) ∧
  q.out = q.left ++ shiirsha

-- coverage: 6.1.62 | exactHeadVowel | Give śīrṣa without n before an adjacent vowel-initial taddhita, preserving the entire left context.
-- reading: 6.1.62 | exactHeadVowel | Kāśikā extends to compound-final śiras and distinguishes this from the y environment | Segmented stem, effective interveners and actual affix after marker separation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactHeadVowel : RuleExact "6.1.62" vowelHead HeadVowel := by
  constructor
  · intro q
    have h : q.following.body.head?.any Phone.vowel = true ↔
        ∃ v rest, q.following.body = v :: rest ∧ v.vowel = true := by
      cases q.following.body <;> simp
    simp [vowelHead,HeadVowel,immediate,shiras_vowel_iff,h,and_assoc]
    intro _ _ f v rest eq hv
    rw [(shiras_vowel_iff _).mpr ⟨f,h.mpr ⟨v,rest,eq,hv⟩⟩]
  · exact ⟨⟨[.p .h,.p .a,.p .s,.p .t,.p .i],shiras,[],inj,false,
      [.p .h,.p .a,.p .s,.p .t,.p .i] ++ shiirsha⟩,by decide⟩
  · exact ⟨⟨[],shiras,[],inj,false,shiirshan⟩,by decide⟩

/-!
64–65 take the lexical initial after indicatory letters have been
removed. Only the nominated initial is rewritten. In particular these
are not reverse tests for reconstructing a lexical ṣ or ṇ from a dental.
For ṣṭhivu the Nyāsa allows either a retroflex or an underlying dental
second stop. We protect both representations, and read ṣvaṣk as in
the Puṣpā edition, also allowing the spelling ṣvakk in the Nyāsa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.64.htm
-/
structure Initial where
  kind : Source
  first : Phone
  rest : Form
  out : Form

def sthivDental : Form := [.p .«ṣ»,.p .th,.p .i,.p .v]
def svakk : Form := [.p .«ṣ»,.p .v,.p .a,.p .k,.p .k]

def lowerS (q : Initial) :=
  let w := q.first :: q.rest
  q.first == .p .«ṣ» && ![sthivDental,svakk].contains w &&
    rootStart q.kind w == .p .s :: q.rest && q.out == rootStart q.kind w

def DentalS (q : Initial) :=
  q.kind = .lexicalRoot ∧ q.first = .p .«ṣ» ∧
  q.first :: q.rest ≠ sthiv ∧ q.first :: q.rest ≠ sthivDental ∧
  q.first :: q.rest ≠ svask ∧ q.first :: q.rest ≠ svakk ∧ q.out = .p .s :: q.rest

-- coverage: 6.1.64 | exactDentalS | Replace root-initial ṣ by s, preserving the tail and excluding nominal derivatives, ṣṭhiv and ṣvaṣk.
-- reading: 6.1.64 | exactDentalS | Kāśikā including the prohibitions and the variants of the two protected roots discussed in the Nyāsa | Source class and upadeśa phones after marker loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDentalS : RuleExact "6.1.64" lowerS DentalS := by
  constructor
  · intro q
    by_cases h : q.first = .p .«ṣ»
    · simp only [lowerS,DentalS,h,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true]
      by_cases g : rootStart q.kind (.p .«ṣ» :: q.rest) = .p .s :: q.rest
      · have hh := (initial_sibilant _ _).mp g
        rw [g]
        simp [hh.1,hh.2.1,hh.2.2,and_assoc]
      · simp [g]
        exact fun k a _ b _ _ => g ((initial_sibilant _ _).mpr ⟨k,a,b⟩)
    · simp [lowerS,DentalS,h]
  · exact ⟨⟨.lexicalRoot,.p .«ṣ»,[.p .a,.p .h],[.p .s,.p .a,.p .h]⟩,by decide⟩
  · exact ⟨⟨.lexicalRoot,.p .«ṣ»,[.p .«ṭh»,.p .i,.p .v],[.p .s,.p .«ṭh»,.p .i,.p .v]⟩,by decide⟩

def lowerN (q : Initial) :=
  let w := q.first :: q.rest
  q.first == .p .«ṇ» && rootStart q.kind w == .p .n :: q.rest &&
    q.out == rootStart q.kind w

def DentalN (q : Initial) :=
  q.kind = .lexicalRoot ∧ q.first = .p .«ṇ» ∧ q.out = .p .n :: q.rest

-- coverage: 6.1.65 | exactDentalN | Change only initial ṇ to n in a lexical root, excluding denominal and non-root uses.
-- reading: 6.1.65 | exactDentalN | Kāśikā carries initial root position and excludes a subdhātu | Morphological class and root phones in upadeśa | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDentalN : RuleExact "6.1.65" lowerN DentalN := by
  constructor
  · intro q
    by_cases h : q.first = .p .«ṇ»
    · cases k : q.kind <;> simp [lowerN,DentalN,h,k,initial_nasal]
      rw [(initial_nasal _ _).mpr rfl]
    · simp [lowerN,DentalN,h]
  · exact ⟨⟨.lexicalRoot,.p .«ṇ»,[.ii],[.p .n,.ii]⟩,by decide⟩
  · exact ⟨⟨.denominative,.p .«ṇ»,[.ii],[.p .n,.ii]⟩,by decide⟩


/-! 66 uses the entire vaL range, including v and excluding y.
Evaluate at any junction, including internal ones in an affix, prior
to the loss in 67. The lexical exception of vraśc and the like is
explained by upadeśa-sāmarthya. We take it as the inherited initial
cluster of a root, even when a prefix or a copy now precedes it.
The history distinguishes this from a newly established adjacency.
See the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.66.htm .
-/
inductive Junction where
  | citationOnset | newOnset | internal | across
  deriving DecidableEq

structure Loss where
  before : Form
  here : Phone
  after : Form
  history : Junction
  out : Form

def loseGlide (q : Loss) :=
  let keep := glideResidue q.here q.after
  q.history != .citationOnset && keep.isEmpty && q.out == q.before ++ keep ++ q.after

def LostGlide (q : Loss) :=
  q.history ≠ .citationOnset ∧ (q.here = .p .v ∨ q.here = .p .y) ∧
  (∃ z zs, q.after = z :: zs ∧ z.radical ∈ decode .v 14) ∧
  q.out = q.before ++ q.after

-- coverage: 6.1.66 | exactGlide | Delete v or y immediately before vaL in roots and non-roots while protecting the lexical onset of vraśc and like roots.
-- reading: 6.1.66 | exactGlide | Kāśikā at any junction prior to loss of singleton v, with original root clusters preserved on the Nyāsa explanation | Adjacent sounds and origin of the cluster, before external effects | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGlide : RuleExact "6.1.66" loseGlide LostGlide := by
  constructor
  · intro q
    simp only [loseGlide,LostGlide,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff,
      beq_iff_eq,glide_deletion_iff,and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro p
    apply and_congr_right
    intro r
    rw [(glide_deletion_iff _ _).mpr ⟨p,r⟩,List.append_nil]
  · exact ⟨⟨[.uu],.p .y,[.p .v],.across,[.uu,.p .v]⟩,by decide⟩
  · exact ⟨⟨[],.p .v,[.p .r,.p .a,.p .«ś»,.p .c],.citationOnset,
      [.p .r,.p .a,.p .«ś»,.p .c]⟩,by decide⟩

/-- The common vi of kvip, kvin, ṇvi etc. is identified after separating
distinctive markers. Keep an i used only for recitation in this common
designation, then test the actual residue for singleton v. This separates
the two stages of analysis from accidental homophony of an ending. -/
structure ViSite where
  prior : Form
  family : Family
  citation : Form
  body : Form
  out : Form

def loseVi (q : ViSite) :=
  q.family == .krt && q.citation == [.p .v,.p .i] && !q.body.isEmpty &&
    (viResidue q.body).isEmpty && q.out == q.prior ++ viResidue q.body

def LostVi (q : ViSite) :=
  q.family = .krt ∧ q.citation = [.p .v,.p .i] ∧
    q.body = [.p .v] ∧ q.out = q.prior

-- coverage: 6.1.67 | exactVi | Delete the complete singleton v of the vi family of kṛt suffixes, excluding the overt vi of darvi and like forms.
-- reading: 6.1.67 | exactVi | Kāśikā common vi independent of distinctive markers, after any prior effect on a glide | Common suffix citation, actual body excluding recitation vowels and prior stem after 66 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVi : RuleExact "6.1.67" loseVi LostVi := by
  constructor
  · intro q
    by_cases h : q.body = [.p .v] <;> simp [loseVi,LostVi,viResidue,h,and_assoc]
  · exact ⟨⟨[.uu],.krt,[.p .v,.p .i],[.p .v],[.uu]⟩,by decide⟩
  · exact ⟨⟨[.uu],.krt,[.p .v,.p .i],[.p .v,.p .i],[.uu]⟩,by decide⟩

/-- Check the order on an arbitrary stem ending in y. -/
theorem twoLosses (pre : Form) :
    loseGlide ⟨pre,.p .y,[.p .v],.across,pre ++ [.p .v]⟩ = true ∧
    loseVi ⟨pre,.krt,[.p .v,.p .i],[.p .v],pre⟩ = true ∧
    loseGlide ⟨pre,.p .y,[],.across,pre⟩ = false := by
  have h : glideResidue (.p .y) [.p .v] = [] := by decide
  simp [loseGlide,loseVi,h,viResidue,show glideResidue (.p .y) [] = [.p .y] from by decide]


/-- The input ending has at least one surviving sound. Already absent
endings offer no candidate for these deletions. Results are the entire
stem with the surviving portion of the ending. -/
structure LossSite where
  left : Form
  last : Phone
  feminine : Feminine
  ending : Ending
  vocative : Bool
  first : Phone
  rest : Form
  out : Form

def loss68 (q : LossSite) :=
  let suffix := endingResidue q.last q.feminine q.ending (q.first :: q.rest)
  suffix.isEmpty && q.out == q.left ++ [q.last] ++ suffix

def EndingLoss (q : LossSite) :=
  ((q.ending = .su ∧ (q.last.hal = true ∨ (q.feminine = .ngi ∧ q.last = .ii) ∨
    (q.feminine = .aap ∧ q.last = .aa))) ∨
    ((q.ending = .ti ∨ q.ending = .si) ∧ q.last.hal = true)) ∧
  q.first.hal = true ∧ q.rest = [] ∧ q.out = q.left ++ [q.last]

-- coverage: 6.1.68 | exactEnding | Delete singleton consonantal su, ti or si after a consonant and su also after long feminine ṅī or āp.
-- reading: 6.1.68 | exactEnding | Kāśikā distinguishes si from sic and requires actual length in the two feminine classes | Ending identity and residue, effective final sound and source of a feminine vowel | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEnding : RuleExact "6.1.68" loss68 EndingLoss := by
  constructor
  · intro q
    simp only [loss68,EndingLoss,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq,
      ending_loss_iff,and_assoc]
    apply and_congr_right
    intro e
    apply and_congr_right
    intro f
    apply and_congr_right
    intro r
    rw [(ending_loss_iff _ _ _ _ _).mpr ⟨e,f,r⟩,List.append_nil]
  · exact ⟨⟨[],.ii,.ngi,.su,false,.p .s,[],[.ii]⟩,by decide⟩
  · exact ⟨⟨[],.ii,.neither,.su,false,.p .s,[],[.ii]⟩,by decide⟩

def loss69 (q : LossSite) :=
  let suffix := vocativeResidue q.vocative q.last q.first q.rest
  suffix == q.rest && q.out == q.left ++ [q.last] ++ suffix

def AddressLoss (q : LossSite) :=
  q.vocative = true ∧ (q.last.radical = .e ∨ q.last.radical = .o ∨ q.last.short = true) ∧
  q.first.hal = true ∧ q.out = q.left ++ (q.last :: q.rest)

-- coverage: 6.1.69 | exactAddress | Delete a consonant of sambuddhi adjacent to nominal e, o or a short vowel, preserving any tail.
-- reading: 6.1.69 | exactAddress | Kāśikā carries hal but drops apṛkta and covers substituted endings after coalescence | Nominal stem and current ending phonemes with technical vocative designation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAddress : RuleExact "6.1.69" loss69 AddressLoss := by
  constructor
  · intro q
    simp only [loss69,AddressLoss,Bool.and_eq_true,beq_iff_eq,vocative_loss_iff,and_assoc]
    apply and_congr_right
    intro v
    have en : q.last.radical ∈ decode .e 3 ↔
        q.last.radical = .e ∨ q.last.radical = .o := by
      simp [show decode .e 3 = [.e,.o] from by decide]
    rw [← or_assoc,← en]
    apply and_congr_right
    intro hv
    apply and_congr_right
    intro f
    rw [(vocative_loss_iff _ _ _ _).mpr ⟨v,hv,f⟩,List.append_assoc]
    rfl
  · exact ⟨⟨[],.p .a,.neither,.su,true,.p .m,[],[.p .a]⟩,by decide⟩
  · exact ⟨⟨[],.p .a,.neither,.su,false,.p .m,[],[.p .a]⟩,by decide⟩

/-- Evaluate at the root level. A shortening obtained only at a later
external step, such as neuter shortening in grāmaṇi, is invisible here.
The caller provides the internal form in addition to the surface final
whenever these differ. -/
inductive View where
  | internal
  | external (earlier : Phone)
  deriving DecidableEq

structure TukSite where
  front : Form
  last : Phone
  view : View
  root : Bool
  following : Affix
  out : Form

def internalLast (q : TukSite) :=
  match q.view with
  | .internal => q.last
  | .external x => x

def krtT (q : TukSite) :=
  let x := internalLast q
  let stem := beforeKrt q.front x q.following
  q.root && stem == q.front ++ [x,.p .t] && q.out == stem

def Tuk (q : TukSite) :=
  q.root = true ∧ (internalLast q).short = true ∧ q.following.family = .krt ∧
  Sound.p ∈ q.following.markers ∧ q.out = q.front ++ [internalLast q,.p .t]

def kvip : Affix := ⟨.krt,[.k,.p],[.p .v]⟩

-- coverage: 6.1.71 | exactKrtT | Attach t after a short root-final vowel before p-marked kṛt, ignoring later external shortening.
-- reading: 6.1.71 | exactKrtT | Kāśikā root-level tuk including kvip and lyap, with a later neuter short vowel invisible | Root analysis, internal and observed final phones and immediate affix with markers | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKrtT : RuleExact "6.1.71" krtT Tuk := by
  constructor
  · intro q
    simp only [krtT,Tuk,Bool.and_eq_true,beq_iff_eq,krt_tuk_iff,and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro v
    apply and_congr_right
    intro k
    apply and_congr_right
    intro p
    rw [(krt_tuk_iff _ _ _).mpr ⟨v,k,p⟩]
  · exact ⟨⟨[.p .c],.p .i,.internal,true,kvip,[.p .c,.p .i,.p .t]⟩,by decide⟩
  · exact ⟨⟨[.p .«ṇ»],.p .i,.external .ii,true,kvip,[.p .«ṇ»,.p .i,.p .t]⟩,by decide⟩


/-! The saṃhitā heading. The location of the proposed edit is the
junction of its target and conditioning sound, as specified in the Nyāsa.
The downstream rule supplies the change at this junction under its other
conditions. The heading acts uniformly on the resulting proposals,
preserving order and multiplicity, even for identical spellings.
Contact is recomputed on each pair of sound events under 1.4.109.
The right endpoint is *before* anudāttaṃ padam ekavarjam, numbered
6.1.158 in the pinned text.
-/
structure Edit where
  focus : Nat
  result : Form
  deriving DecidableEq

structure Stream where
  scale : Nat
  events : List Batch.B018.Segment

def contactAt (s : Stream) (x : Edit) : Person.Contact := ⟨s.scale,s.events,x.focus⟩

def simultaneous (s : Stream) (xs : List Edit) :=
  xs.filter fun x => Person.closeRun (contactAt s x)

inductive AtContact (s : Stream) : List Edit → List Edit → Prop where
  | nil : AtContact s [] []
  | keep {x xs ys} : Person.closeSpec (contactAt s x) → AtContact s xs ys →
      AtContact s (x :: xs) (x :: ys)
  | skip {x xs ys} : ¬Person.closeSpec (contactAt s x) → AtContact s xs ys →
      AtContact s (x :: xs) ys

private theorem contactIff (s : Stream) (xs ys : List Edit) :
    AtContact s xs ys ↔ ys = simultaneous s xs := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep h _ ih => simp [simultaneous,List.filter_cons,Person.exactContact.iff_spec,h,ih]
    | skip h _ ih => simp [simultaneous,List.filter_cons,Person.exactContact.iff_spec,h,ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      by_cases h : Person.closeSpec (contactAt s x)
      · simpa [simultaneous,List.filter_cons,Person.exactContact.iff_spec,h] using AtContact.keep h ih
      · simpa [simultaneous,List.filter_cons,Person.exactContact.iff_spec,h] using AtContact.skip h ih

structure ScopeQuery where
  source : Catalog.Ref
  stream : Stream
  plans : List Edit
  out : List Edit

def gate (q : ScopeQuery) :=
  q.source.a == 6 && q.source.p == 1 && decide (72 < q.source.n) &&
    decide (q.source.n < 158) && q.out == simultaneous q.stream q.plans

def Governed (q : ScopeQuery) :=
  q.source.a = 6 ∧ q.source.p = 1 ∧ 73 ≤ q.source.n ∧ q.source.n ≤ 157 ∧
    AtContact q.stream q.plans q.out

def dairy : Stream :=
  ⟨2,[⟨"i",0,6⟩,⟨"a",9,6⟩,⟨"i",18,6⟩,⟨"a",34,6⟩]⟩

def yanPlan (i : Nat) : Edit := ⟨i,beforeVowel (.p .i)⟩

-- coverage: 6.1.72 | exactContactScope | For every prescription from 6.1.73 through 6.1.157 retain exactly its proposals at saṃhitā junctions in order.
-- reading: 6.1.72 | exactContactScope | Kāśikā exclusive endpoint at 158, Nyāsa contact between target and conditioner with the half-mātrā criterion of 1.4.109 | Rule source, timed utterance and edits satisfying the rule's independent conditions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactContactScope : RuleExact "6.1.72" gate Governed := by
  constructor
  · intro q
    have h : q.source.n < 158 ↔ q.source.n ≤ 157 := by omega
    have k : 72 < q.source.n ↔ 73 ≤ q.source.n := by omega
    simp [gate,Governed,contactIff,and_assoc,h,k]
  · exact ⟨⟨⟨6,1,77⟩,dairy,[yanPlan 0,yanPlan 2],[⟨0,[.p .y]⟩]⟩,by decide⟩
  · exact ⟨⟨⟨6,1,77⟩,dairy,[yanPlan 0,yanPlan 2],[yanPlan 0,yanPlan 2]⟩,by decide⟩

example (s : Stream) (p : List Edit) : gate ⟨⟨6,1,158⟩,s,p,simultaneous s p⟩ = false := by
  rfl


/-!
### The thirteen substitutions in 6.1.63

Here we follow the Siddhāntakaumudī and the Sanskrit explanation at
https://sanskritvidya.com/panini/6/1/63 . They take āsya 'mouth' as
the thirteenth base, expressly correcting the āsana of the Kāśikā.
Follow the explanation there in taking the option for each of the
thirteen entries, and śas-prabhṛti as the sixteen suffixes from
accusative plural to locative plural. This is the sūtra on that
reading, before any supplementary vārttikas. It makes no distributional
prediction about where alternative forms are actually attested. The
extension by resemblance to other Vedic environments in the Mahābhāṣya
is a different scope reading.

The stem keys identify the corresponding lexical senses. The output is
the complete replacement of the designated stem, prior to later loss of
a, n or other changes. Use the earlier classifier for twelve members,
but take the two conflicting thirteenth candidates out of its domain.
-/
inductive WeakKey where
  | pada | danta | nasika | masa | hrdaya | nisa | asrj | yusa
  | dosa | yakrt | sakrt | udaka | asya | asana | other
  deriving DecidableEq

def WeakKey.text : WeakKey → String
  | .pada => "pāda" | .danta => "danta" | .nasika => "nāsikā" | .masa => "māsa"
  | .hrdaya => "hṛdaya" | .nisa => "niśā" | .asrj => "asṛj" | .yusa => "yūṣa"
  | .dosa => "doṣa" | .yakrt => "yakṛt" | .sakrt => "śakṛt" | .udaka => "udaka"
  | .asya => "āsya" | .asana => "āsana" | .other => ""

def WeakKey.alternate : WeakKey → Option String
  | .asya => some "āsan"
  | .asana | .other => none
  | k => weakStem k.text

def Corresponds : WeakKey → String → Prop
  | .pada, x => x = "pad"
  | .danta, x => x = "dat"
  | .nasika, x => x = "nas"
  | .masa, x => x = "mās"
  | .hrdaya, x => x = "hṛd"
  | .nisa, x => x = "niś"
  | .asrj, x => x = "asan"
  | .yusa, x => x = "yūṣan"
  | .dosa, x => x = "doṣan"
  | .yakrt, x => x = "yakan"
  | .sakrt, x => x = "śakan"
  | .udaka, x => x = "udan"
  | .asya, x => x = "āsan"
  | _, _ => False

private theorem correspondence (k : WeakKey) (x : String) :
    k.alternate = some x ↔ Corresponds k x := by
  have hs (y : String) : some y = some x ↔ x = y := by simp [eq_comm]
  cases k <;> simp only [Corresponds]
  all_goals first | apply hs | exact iff_of_false (by intro e; cases e) id

structure WeakSite where
  key : WeakKey
  slot : Option (Fin 7 × Fin 3)
  out : String

def weakProposals (q : WeakSite) : List String :=
  match q.slot, q.key.alternate with
  | some (k,n), some x => if 5 ≤ 3 * k.val + n.val then [q.key.text,x] else []
  | _, _ => []

def weakRun (q : WeakSite) := (weakProposals q).contains q.out

def WeakLaw (q : WeakSite) :=
  (∃ k n, q.slot = some (k,n) ∧ ((k.val = 1 ∧ n.val = 2) ∨ 2 ≤ k.val)) ∧
  ∃ x, Corresponds q.key x ∧ (q.out = q.key.text ∨ q.out = x)

-- coverage: 6.1.63 | exactWeak | Allow unchanged and substituted bases for all thirteen lexical entries in exactly the sixteen śas-through-sup slots.
-- reading: 6.1.63 | exactWeak | Siddhāntakaumudī and Sanskrit explanation, śasādau vā with āsya as the final source, before supplements | Lexical identity and actual inflectional slot before further phonology | https://sanskritvidya.com/panini/6/1/63
theorem exactWeak : RuleExact "6.1.63" weakRun WeakLaw := by
  constructor
  · rintro ⟨k,slot,r⟩
    cases slot with
    | none => simp [weakRun,weakProposals,WeakLaw]
    | some pair =>
      obtain ⟨c,n⟩ := pair
      have hs : 5 ≤ 3 * c.val + n.val ↔ (c.val = 1 ∧ n.val = 2) ∨ 2 ≤ c.val := by omega
      cases ha : k.alternate <;>
        simp [weakRun,weakProposals,WeakLaw,← correspondence,ha,List.contains_iff_mem,
          List.mem_ite_nil_right,hs,and_assoc,exists_and_left]
  · exact ⟨⟨.asya,some (1,2),"āsan"⟩,by decide⟩
  · exact ⟨⟨.asana,some (1,2),"āsan"⟩,by decide⟩

example : weakRun ⟨.pada,some (1,1),"pad"⟩ = false ∧
    weakRun ⟨.pada,some (1,2),"pad"⟩ = true ∧
    weakRun ⟨.pada,some (1,2),"pāda"⟩ = true := by decide

end Panini.Certified.LexicalChanges

