import Panini.Whole.Possess
import Panini.Whole.Attachment
import Panini.Whole.EkaCopy
import Panini.Certified.VedicSubstitutes
import Panini.Certified.WordEndings
import Panini.Certified.SoundRestrictions

/-!
# Two nasals at one apparent junction

The Kāśikā at 7.1.76 and 8.2.16 cites akṣaṇvatā lāṅgalena and
asthanvantaṃ yad anasthā bibharti. Follow the Nyāsa at 8.2.16. The
nasal of anaṅ falls. The later nuṭ is initial in the affix, so that
it can undergo ṇatva while the old pada-final n could not. The
augment is invisible to the earlier substitution for m. The veto
called 8.4.36 there is padāntasya, 8.4.37 in the project numbering.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm

Only the attested anaṅ + matup route, with no added corpus records,
extra yavādi members or alternative Vedic readings. Input gives an
ordinary possession in the abundance reading and a cardinal count
of the bearer. Follow masculine/neuter instrumental singular only.
The observed suffix context licenses the inner replacement. The
instrumental asthanvatā is a prediction, not the quoted accusative.
No final pitch, external sandhi or inference of lexical identity.
GomatiWord treats ordinary bases, DayLoss treats ahan, and FinalCluster
treats a final consonant pair. Here an internal taddhita boundary moves
one place despite identical concatenated segments.
-/

namespace Panini.Whole.EndNames

open Batch Certified
open B163 (Four)
open B126 (Phone Form)
open Grammar.Phonemes (to126)
open ClusterChanges (lit)

structure Input where
  lemma : Four
  bearer : Nat
  observations : List (String × Nat × Possess.Sense)
  source : B106.Vibhakti := .nom
  target : B106.Vibhakti := .gen
  count : Nat := 1
  vedic : Bool := true

def scene (x : Input) : Possess.Scene :=
  {stem := (x.lemma.front ++ [B163.Phone.listed .i]).map Possess.Letter.phone
   sense := .ordinary, purpose := .description .abundance
   bearer := x.bearer, observations := x.observations, source := x.source, target := x.target}

def key (w : Four) := Integration.Nasal.spell (w.front ++ [.listed .i])

def Supported (x : Input) :=
  x.source = .nom ∧ (x.target = .gen ∨ x.target = .loc) ∧
    (key x.lemma,x.bearer,Possess.Sense.ordinary) ∈ x.observations

def offered (x : Input) :=
  (Possess.pipeline.outputs (scene x)).contains (key x.lemma,.matup)

theorem offered_iff (x : Input) : offered x = true ↔ Supported x := by
  have k : (scene x).word = key x.lemma := by
    cases x with
    | mk w _ _ _ _ _ _ => cases w <;> rfl
  rw [offered,List.contains_iff_mem,Possess.complete,Possess.Derives,Possess.Base]
  simp [Possess.Licensed,Possess.Standing,Possess.Idiom,Possess.Figurative,
    Supported,k,show (scene x).purpose = .description .abundance from rfl,
    show (scene x).sense = .ordinary from rfl]
  <;> rfl

def Recognized (w : Four) := w = .aksi ∨ w = .asthi

def site (w : Four) (v : Bool) : NasalPositions.EndingSite :=
  ⟨[],.known w,none,[.listed .m,.listed .a,.listed .t,.listed .u,.listed .p],v,false⟩

def original (w : Four) : B163.Form :=
  ⟨w.front ++ [.listed .a,.listed .n], some w.front.length⟩

def changes (w : Four) (v : Bool) :=
  NasalPositions.change (VedicSubstitutes.witnessed []) [.listed .a,.listed .n] (site w v)

/-- The six built-in observations include other cases and other
endings. Only two observations can witness this particular site. -/
theorem recognition (w : Four) (v : Bool) (f : B163.Form) :
    f ∈ changes w v ↔ (v = true ∧ Recognized w) ∧ f = original w := by
  have h := VedicSubstitutes.exactVedicAn.iff_spec ⟨[],⟨site w v,f⟩⟩
  rw [VedicSubstitutes.vedicAn,CompoundGender.check_iff] at h
  rw [changes,h]
  constructor
  · rintro ⟨⟨hv,t,mem,hw,hp,_⟩,m,hm,ho⟩
    change NasalPositions.Lexeme.known w = .known m at hm
    cases hm
    refine ⟨⟨hv,?_⟩,by simpa [site,original] using ho⟩
    simp only [VedicSubstitutes.vedicTokens,List.append_nil,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases w <;> first | exact .inl rfl | exact .inr rfl |
        simp [site,NasalPositions.EndingSite.env,NasalPositions.Lexeme.sounds,B163.Four.front] at hw
  · rintro ⟨⟨rfl,hk⟩,rfl⟩
    rcases hk with rfl|rfl <;> exact (VedicSubstitutes.exactVedicAn.iff_spec _).mp (by decide)

def beginForms (x : Input) :=
  if offered x then changes x.lemma x.vedic else []

-- connects: Panini.Whole.Possess | Panini.Certified.VedicSubstitutes | begun | Select the same lexical base with matup using the bearer record, then require anaṅ evidence for that non-case suffix.
theorem begun (x : Input) (f : B163.Form) :
    f ∈ beginForms x ↔
      (Supported x ∧ x.vedic = true ∧ Recognized x.lemma) ∧ f = original x.lemma := by
  simp only [beginForms,List.mem_ite_nil_right,offered_iff,recognition,and_assoc]

/-! The svādi boundary is determined before the m-to-v change. -/

def edge (ys : Form) (title : Bases.Title) : Bases.Edge :=
  let a : Bases.Suffix :=
    {family := .afterSupThroughKap "matup",markers := [.u,.p],onset := .m,sense := .has}
  ⟨ys.map Phone.radical,some a,title⟩

def pada (ys : Form) :=
  Bases.classify Bases.svadi (edge ys .pada) && !Bases.classify Bases.bha (edge ys .bha)

theorem boundary (ys : Form) : pada ys = true := by
  rw [pada,Bool.and_eq_true,Bases.exactSvadi.iff_spec,Bool.not_eq_true',← Bool.not_eq_true,
    Bases.exactBha.iff_spec]
  refine ⟨⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,rfl⟩,?_⟩
  rintro ⟨s,hs,_,_,k,_⟩
  cases hs
  exact (by decide : ¬ (Sound.m = .y ∨ Sound.m ∉ decode .h 14)) k

def deletion (ys : Form) : WordEndings.Nominal :=
  {front := ys.dropLast, last := ys.getLast?.getD (.p .i), pada := pada ys,
   out := ys.dropLast}

def replacement (name : String) (left : Form) : WordEndings.AffixSite :=
  {key := name,stem := left}

def insertion (old : Form) (v : Bool) (q : WordEndings.AffixSite) : WordEndings.AffixSite :=
  {q with stem := old, vedic := v, form := q.out, out := .p .n :: q.out}

structure History where
  before : B163.Form
  left : Form
  changed : Form
  right : Form
  deriving DecidableEq, Repr

def shift (name : String) (v : Bool) (f : B163.Form) : Option History :=
  let ys := f.body.map to126
  let d := deletion ys
  let q := replacement name d.out
  let r := insertion ys v q
  if WordEndings.dropN d && WordEndings.maVat q && WordEndings.nutMat r then
    some ⟨f,d.out,q.out,r.out⟩
  else none

def front (w : Four) := w.front.map to126
def vat : Form := [.p .v,.p .a,.p .t]
def moved (w : Four) : History :=
  ⟨original w,front w ++ [.p .a],vat,.p .n :: vat⟩

-- connects: Panini.Certified.Bases | Panini.Certified.WordEndings | shifted | The svādi edge licenses removal of the stem nasal, but nuṭ reads the historical ending and prefixes the changed affix.
theorem shifted (w : Four) :
    shift (key w) true (original w) = some (moved w) := by
  let ys := (original w).body.map to126
  let d := deletion ys
  let q := replacement (key w) d.out
  have lose : WordEndings.dropN d = true := by
    rw [WordEndings.exactDropN.iff_spec]
    exact ⟨⟨rfl,boundary ys,by cases w <;> rfl,rfl⟩,rfl⟩
  have change : WordEndings.maVat q = true := by
    rw [WordEndings.exactMaVat.iff_spec]
    refine ⟨⟨rfl,rfl,?_,by simp [q,replacement]⟩,.inl ⟨.p .a,(front w).reverse,?_,.inr (.inl rfl)⟩,
      ⟨[.p .a,.p .t],rfl,rfl⟩⟩
    · change key w ∉ WordEndings.yavaList
      cases w <;> decide
    · cases w <;> rfl
  have add : WordEndings.nutMat (insertion ys true q) = true := by
    rw [WordEndings.exactNutMat.iff_spec]
    exact ⟨rfl,rfl,⟨front w,by cases w <;> rfl⟩,rfl⟩
  dsimp only [q,d,ys] at lose change add
  simp only [shift,lose,change,add,Bool.and_self,if_true]
  cases w <;> rfl

/-! Count and add ṭā on the pre-Tripādī analysis. This ending is
weak. Its only surviving segment is ā and no num enters mat here. -/

def instrument (k : Nat) (f : B163.Form) :=
  let b := Integration.Nasal.spell f.body ++ "mat"
  let ending := Nominal.notationOf (Nominal.recorded .instr .sg)
  Nominal.acceptsNumber .instr k .sg &&
  Feminines.inflect ⟨.stem,b,.instr,.sg,b,ending⟩ &&
  EkaCopy.residue .instrumental == [B008.oral .aa]

-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | instrumental | At the counted singular attach the live ṭā to the possessive before scheduling the terminal changes.
theorem instrumental (k : Nat) (f : B163.Form) :
    instrument k f = true ↔ k = 1 := by
  have a : EkaCopy.residue .instrumental = [B008.oral .aa] := rfl
  simp [instrument,Nominal.number_iff,Nominal.Numbered,(Nominal.recitations .instr .sg).2.1,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal,a]

/-- At this boundary the intervening sound is the short a of anaṅ.
The right context for the veto ends at the edge of the n's own pada. -/
def interval (src target replacementSound : Sound) : ClusterChanges.Span :=
  {ClusterChanges.propose (lit src) [lit .a] replacementSound with target := lit target}

def turn (src target : Sound) (remaining : Form) :=
  if ClusterChanges.separated ⟨interval src target .«ṇ»,0,0⟩ &&
      !SoundRestrictions.boundary ⟨interval src target .n,remaining.map ClusterChanges.Letter.plain⟩
  then Sound.«ṇ» else target

-- connects: Panini.Certified.ClusterChanges | Panini.Certified.SoundRestrictions | resolved | The path across a gives ṇ only if the nasal belongs to a pada with further sound.
theorem resolved (src : Sound) (tail : Form) :
    turn src .n tail =
      if (src = .r ∨ src = .«ṣ» ∨ src = .«ṛ») ∧ tail ≠ [] then .«ṇ» else .n := by
  have path (z : Sound) : ClusterChanges.Path (interval src .n z) ↔
      src = .r ∨ src = .«ṣ» ∨ src = .«ṛ» := by
    have a : ClusterChanges.Transparent (.segment (.plain (.p .a))) :=
      (ClusterChanges.clear_iff _).mp (by decide)
    simp [ClusterChanges.Path,interval,ClusterChanges.propose,a,
      ClusterChanges.Cause,lit,ClusterChanges.base,Phone.radical]
  have yes : ClusterChanges.separated ⟨interval src .n .«ṇ»,0,0⟩ = true ↔
      src = .r ∨ src = .«ṣ» ∨ src = .«ṛ» := by
    rw [ClusterChanges.exactSeparated.iff_spec]
    exact ⟨fun h => (path _).mp h.1,fun h => ⟨(path _).mpr h,rfl,by simp [interval,
      ClusterChanges.propose],rfl⟩⟩
  have veto : SoundRestrictions.boundary
      ⟨interval src .n .n,tail.map ClusterChanges.Letter.plain⟩ = true ↔
      (src = .r ∨ src = .«ṣ» ∨ src = .«ṛ») ∧ tail = [] := by
    have keep : ClusterChanges.Keeps (interval src .n .n) := rfl
    rw [SoundRestrictions.exactBoundaryVeto.iff_spec]
    cases tail with
    | nil => simp [SoundRestrictions.AtEdge,keep,path]
    | cons p ps =>
      exact ⟨fun h => (h.2.1 (.plain p) List.mem_cons_self).elim,fun h => (List.cons_ne_nil _ _ h.2).elim⟩
  by_cases h : src = .r ∨ src = .«ṣ» ∨ src = .«ṛ» <;>
    simp [turn,← Bool.not_eq_true,yes,veto,h]

def trigger (xs : Form) := (xs.dropLast.getLast?.getD (.p .a)).radical

def speak (h : History) : String :=
  match h.left.getLast?, h.right with
  | some (.p .a), .p target :: tail =>
    let right := tail ++ [.aa]
    EkaCopy.spell (h.left ++ .p (turn (trigger h.left) target right) :: right)
  | _, _ => EkaCopy.spell (h.left ++ h.right ++ [.aa])

/-- Independent spelling criterion. A single nasal follows the short
a. Its place depends on the consonant of the original lexical base. -/
def expected (w : Four) : String :=
  EkaCopy.spell (front w ++ [.p .a,.p (if w = .aksi then .«ṇ» else .n),.p .v,.p .a,.p .t,.aa])

theorem spoken (w : Four) : speak (moved w) = expected w := by
  have expose : speak (moved w) = EkaCopy.spell ((front w ++ [.p .a]) ++
      .p (turn (trigger (front w ++ [.p .a])) .n (vat ++ [.aa])) :: (vat ++ [.aa])) := by
    cases w <;> rfl
  rw [expose,resolved]
  cases w <;> rfl

def finish (x : Input) (f : B163.Form) : Option (History × String) :=
  if instrument x.count f then
    (shift (key x.lemma) x.vedic f).map (fun t => (t,speak t))
  else none

def Domain (x : Input) :=
  Supported x ∧ x.vedic = true ∧ Recognized x.lemma ∧ x.count = 1

def Reading (x : Input) (t : History) (s : String) :=
  Domain x ∧ t = moved x.lemma ∧ s = expected x.lemma

def run (x : Input) := (beginForms x).filterMap (finish x)

-- connects: Panini.Certified.VedicSubstitutes | Panini.Certified.WordEndings | complete | Only a witnessed non-case anaṅ supplies the lost nasal whose historical environment licenses the new affix nasal.
-- connects: Panini.Certified.WordEndings | Panini.Certified.SoundRestrictions | complete | Shift the boundary before applying the pada-final veto. The printed nasal comes from the right member.
theorem complete (x : Input) (t : History) (s : String) :
    (t,s) ∈ run x ↔ Reading x t s := by
  rw [run,List.mem_filterMap]
  constructor
  · rintro ⟨f,h,g⟩
    obtain ⟨⟨a,b,c⟩,rfl⟩ := (begun x f).mp h
    simp only [finish,Option.ite_none_right_eq_some,instrumental,b,shifted,
      Option.map_some',Option.some.injEq,Prod.mk.injEq,spoken] at g
    exact ⟨⟨a,b,c,g.1⟩,g.2.1.symm,g.2.2.symm⟩
  · rintro ⟨⟨a,b,c,k⟩,rfl,rfl⟩
    refine ⟨_,(begun x _).mpr ⟨⟨a,b,c⟩,rfl⟩,?_⟩
    simp [finish,instrumental,k,b,shifted,spoken]

def grammar : Pass Input History String where
  accepts := Domain
  allows := Reading
  run := run
  checked := complete
  progress _ := ⟨fun d => ⟨_,_,d,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem outputs_iff (x : Input) (s : String) :
    s ∈ grammar.outputs x ↔ Domain x ∧ s = expected x.lemma := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,d,_,e⟩ => ⟨d,e⟩,fun ⟨d,e⟩ => ⟨_,d,rfl,e⟩⟩

theorem progress (x : Input) (h : Domain x) :
    (moved x.lemma,expected x.lemma) ∈ run x :=
  (complete ..).mpr ⟨h,rfl,rfl⟩

/-- No search beyond finite reports, the fixed text inventory and
one forward pass through the selected word. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  apply Nat.le_trans (List.length_filterMap_le _ _)
  unfold beginForms
  split
  · cases x.lemma <;> cases x.vedic <;> decide
  · simp

/-- Before ṇatva, retaining the stem nasal would be undetectable
in a transcript without a boundary. The two analyses become audibly
different when the veto is resolved. -/
theorem contrast :
    (moved .aksi).left ++ (moved .aksi).right =
      ((original .aksi).body.map to126) ++ vat ∧
    turn .«ṣ» .n [] = .n ∧ turn .«ṣ» .n (vat ++ [.aa]) = .«ṇ» ∧
    speak (moved .aksi) ≠ EkaCopy.spell
      ((moved .aksi).left ++ [.p (turn .«ṣ» .n [])] ++ vat ++ [.aa]) := by
  rw [resolved,resolved,spoken]
  decide

def plough : Input :=
  {lemma := .aksi,bearer := 7,observations := [("akṣi",7,.ordinary)]}

def bone : Input :=
  {lemma := .asthi,bearer := 9,observations := [("asthi",9,.ordinary)]}

theorem examples :
    grammar.outputs plough = ["akṣaṇvatā"] ∧
    grammar.outputs bone = ["asthanvatā"] := by decide +kernel

theorem controls :
    grammar.outputs {plough with vedic := false} = [] ∧
    grammar.outputs {plough with bearer := 8} = [] ∧
    grammar.outputs {plough with count := 2} = [] ∧
    grammar.outputs {plough with lemma := .dadhi,observations := [("dadhi",7,.ordinary)]} = [] ∧
    "akṣanvatā" ∉ grammar.outputs plough ∧
    "asthaṇvatā" ∉ grammar.outputs bone := by decide +kernel

end Panini.Whole.EndNames
