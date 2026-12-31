import Panini.Certified.AgreementEndings
import Panini.Certified.Absolutives
import Panini.Certified.Reduplication
import Panini.Certified.EndingChanges
import Panini.Certified.RootFormation
import Panini.Certified.AccentBases
import Panini.Grammar.Phonemes
import Panini.Whole.TinSentence

/-!
# A marked ending, one accent on the verb, then sentence accent

Ordinary third-person active present of class III dā, dhā and class II
jāgṛ, daridrā, singular and plural only. The lexical analysis supplies
the class and the regular ślu or luk history. The stem allomorphs after
copy reduction, grade and vowel loss or glide formation are lexical data
here. We check the origin of abhyasta separately, at the earlier stage.
We assume the ordinary unaugmented laṭ readings in these cells. We do
not infer agreement, license the voice, or derive those stem changes.
The result pairs the unaccented IAST word with its vowel contour before
dependent svarita and external sandhi. Context has the scope of TinSentence.

Kāśikā and Nyāsa on the initial accent before -ati, the extension to
a low ending, and the override for listed roots before pit respectively
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.189.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.190.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.192.htm
Nyāsa on the order of jh replacement and suffix accent, Bālamanoramā
on the strong and weak stems of jāgṛ
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.4.htm
The earlier grants and later nighāta and its particle control
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.28.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.30.htm
-/

namespace Panini.Whole.EndingTone
open Batch Certified
open B062 (Number)
open B132 (Pattern)
open B183 (Contour nighata)
open AccentBases (Form Ask)

inductive Root where
  | give | put | wake | poor
  deriving DecidableEq, Repr

def key : Root → String
  | .give => "dA"
  | .put => "DA"
  | .wake => "jAgf"
  | .poor => "daridrA"

inductive Source where
  | copied (h : B123.Host)
  | lexical (e : Reduplication.Entry) (xs : B123.Text)

def source : Root → Source
  | .give => .copied (.one ⟨[.d],.aa,[]⟩)
  | .put => .copied (.one ⟨[.dh],.aa,[]⟩)
  | .wake => .lexical .jagr [.con .j,.vow .aa,.con .g,.vow .rv]
  | .poor => .lexical .daridra
      [.con .d,.vow .a,.con .r,.vow .i,.con .d,.con .r,.vow .aa]

def copy (h : B123.Host) : Reduplication.Doubling :=
  ⟨.root 0 h,.other,.shlu,.other,false,.copied (B123.double h)⟩

def span (h : B123.Host) : Reduplication.Mark :=
  ⟨.chapter (B123.double h),⟨0,(B123.double h).text.length⟩⟩

def recognized : Source → Bool
  | .copied h => Reduplication.perform Reduplication.shluSite (copy h) &&
      Reduplication.mark true (span h)
  | .lexical e xs => Reduplication.lexicalRun ⟨e,xs,⟨0,xs.length⟩⟩

def Origin : Source → Prop
  | .copied h => Reduplication.Shlu (copy h) ∧ Reduplication.Abhyasta (span h)
  | .lexical e xs => Reduplication.LexicalPair ⟨e,xs,⟨0,xs.length⟩⟩

theorem origin_iff (s : Source) : recognized s = true ↔ Origin s := by
  cases s <;> simp only [recognized,Origin,Bool.and_eq_true,Reduplication.exactShlu.iff_spec,
    Reduplication.exactAbhyasta.iff_spec,Reduplication.exactJaks.iff_spec]

def status (r : Root) : EndingChanges.Status :=
  if recognized (source r) then
    match source r with
    | .copied _ => .repeated
    | .lexical .. => .lexical
  else .ordinary

def cell (n : Number) : AgreementEndings.Cell := ⟨.lat,.para,.prathama,n⟩
def raw (n : Number) := B061.basic (cell n).row (cell n).slot

def stem (r : Root) (n : Number) : String :=
  let strong := (raw n).pit
  match r with
  | .give => if strong then "dadA" else "dad"
  | .put => if strong then "daDA" else "daD"
  | .wake => if strong then "jAgar" else "jAgr"
  | .poor => if strong then "daridrA" else "daridr"

def ending (n : Number) := if (raw n).text == "jhi" then "ati" else (raw n).text

def jh (r : Root) (n : Number) : EndingChanges.Jh :=
  {domain := .active, host := (stem r n).toList, status := status r,
   after := ['i'], output := (ending n).toList}

def designation (n : Number) : Absolutives.Designation :=
  let count := match n with | .sg => B063.Count.sg | .du => .du | .pl => .pl
  {basis := .dhatoh,personal := some (.lat,⟨.parasmai,.third,count⟩),
   markers := (raw n).rightIt.toList,out := [.sarvadhatuka]}

def assigned (n : Number) :=
  AgreementEndings.test AgreementEndings.assign ⟨cell n,(raw n).citation⟩

def sarva (n : Number) := Absolutives.assigns (designation n) .sarvadhatuka

def splitEnding (r : Root) (n : Number) :=
  (raw n).citation == "tip" ||
    ((raw n).citation == "jhi" && EndingChanges.doubleRun (jh r n))

def SplitEnding (r : Root) (n : Number) :=
  (raw n).citation = "tip" ∨
    ((raw n).citation = "jhi" ∧ EndingChanges.DoubleAt (jh r n))

/-- Project before accent competition. The unmarked second vowel of -ati
has no independent accent. The source of the first mark is checked below. -/
def suffix (n : Number) : RootFormation.Accent :=
  ⟨(ending n).toList.map (fun c =>
    if B132.isVowel c then .vowel c else .consonant c),false,(raw n).pit⟩

def marked (n : Number) :=
  B032.markFirst (B032.pitch false (raw n).pit) (suffix n).sounds

def prior (n : Number) : Pattern :=
  (marked n).filterMap fun
    | (.consonant _,_) => none
    | (.vowel _,some .udatta) => some .udatta
    | (.vowel _,_) => some .low

def accentOK (n : Number) :=
  if (raw n).pit then RootFormation.run RootFormation.lower ⟨suffix n,marked n⟩
  else RootFormation.run (RootFormation.marked .udatta) ⟨suffix n,marked n⟩

def SuffixAccent (n : Number) : Prop :=
  if (raw n).pit then RootFormation.lowReading ⟨suffix n,marked n⟩
  else RootFormation.acuteReading ⟨suffix n,marked n⟩

def prepare (r : Root) (n : Number) :=
  recognized (source r) && assigned n && sarva n && splitEnding r n && accentOK n

def History (r : Root) (n : Number) : Prop :=
  Origin (source r) ∧ AgreementEndings.assignment ⟨cell n,(raw n).citation⟩ ∧
  Absolutives.SarvaSpec (designation n) ∧ SplitEnding r n ∧ SuffixAccent n

-- connects: Panini.Certified.Reduplication | Panini.Certified.EndingChanges | prepare_iff | The origin of abhyasta controls the jhi replacement at the same host where suffix accent is read.
-- connects: Panini.Certified.AgreementEndings | Panini.Certified.RootFormation | prepare_iff | The actual marked tiṅ supplies the pit condition for the first vowel of the resulting suffix.
theorem prepare_iff (r : Root) (n : Number) : prepare r n = true ↔ History r n := by
  have cls := Absolutives.exactSarva.iff_spec (designation n)
  change sarva n = true ↔ _ at cls
  have ac : accentOK n = true ↔ SuffixAccent n := by
    unfold accentOK SuffixAccent
    split
    · exact RootFormation.exactLow.iff_spec _
    · exact RootFormation.exactAcute.iff_spec _
  simp only [prepare,Bool.and_eq_true,origin_iff,assigned,AgreementEndings.exactTing.iff_spec,
    cls,splitEnding,Bool.or_eq_true,beq_iff_eq,EndingChanges.exactDouble.iff_spec,ac,
    History,SplitEnding,and_assoc]

def form (r : Root) (n : Number) : Form :=
  {base := stem r n,ending := ending n,key := key r,markers := (raw n).rightIt.toList,
   fromL := assigned n,sarva := sarva n,doubled := status r == .repeated,
   priorEnding := prior n}

/-! Select the special pitch in preference to *any* candidate of the
two general rules. In particular the negative premise ranges over all
possible rival contours, not just the proposed initial one. -/

def Preferred (f : Form) (p : Pattern) :=
  AccentBases.ListedPit ⟨f,p⟩ ∨
  ((¬ ∃ q, AccentBases.ListedPit ⟨f,q⟩) ∧
   (AccentBases.BeforeVowel ⟨f,p⟩ ∨ AccentBases.WithoutAcute ⟨f,p⟩))

def strike (f : Form) (k : Nat) :=
  (B130.place .acute k (AccentBases.word f)).map AccentBases.readTone

def pre (f : Form) := strike f (B132.nuclei f.base - 1)

def pick (f : Form) : Option Pattern :=
  if AccentBases.listedPit ⟨f,pre f⟩ then some (pre f)
  else if AccentBases.beforeVowel ⟨f,strike f 0⟩ ||
      AccentBases.withoutAcute ⟨f,strike f 0⟩ then some (strike f 0)
  else none

theorem strike_unique {f : Form} {p : Pattern} {k : Nat}
    (h : AccentBases.Peak ⟨f,p⟩ k) : p = strike f k := by
  have e := h.1
  change k < AccentBases.size f at e
  rw [← AccentBases.size_iff] at e
  rw [strike,AccentBases.acutePattern _ _ e,AccentBases.size_iff]
  exact h.2

theorem special_unique {f : Form} {p : Pattern}
    (h : AccentBases.ListedPit ⟨f,p⟩) : p = pre f :=
  strike_unique h.2.2.2.2

theorem common_unique {f : Form} {p : Pattern}
    (h : AccentBases.BeforeVowel ⟨f,p⟩ ∨ AccentBases.WithoutAcute ⟨f,p⟩) :
    p = strike f 0 := by
  rcases h with h | h <;> exact strike_unique h.2.2.2

theorem pick_iff (f : Form) (p : Pattern) : pick f = some p ↔ Preferred f p := by
  have ex : (∃ q, AccentBases.ListedPit ⟨f,q⟩) ↔ AccentBases.ListedPit ⟨f,pre f⟩ := by
    constructor
    · rintro ⟨q,h⟩
      rwa [← special_unique h]
    · exact fun h => ⟨_,h⟩
  unfold pick Preferred
  rw [ex]
  split
  · rename_i h
    rw [AccentBases.exactPit.iff_spec] at h
    simp only [Option.some.injEq,h,not_true_eq_false,false_and,or_false]
    exact ⟨fun e => e ▸ h,fun k => (special_unique k).symm⟩
  · rename_i h
    rw [AccentBases.exactPit.iff_spec] at h
    have no : ¬ AccentBases.ListedPit ⟨f,p⟩ := fun k => h (ex.mp ⟨p,k⟩)
    simp only [no,h,not_false_eq_true,true_and,false_or]
    split
    · rename_i k
      rw [Bool.or_eq_true,AccentBases.exactRepeated.iff_spec,
        AccentBases.exactUnaccented.iff_spec] at k
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ k,fun u => (common_unique u).symm⟩
    · rename_i k
      rw [Bool.or_eq_true,AccentBases.exactRepeated.iff_spec,
        AccentBases.exactUnaccented.iff_spec] at k
      constructor
      · intro e
        contradiction
      · intro u
        exact (k (by rwa [← common_unique u])).elim

/-! Independent observable prediction for the two cells. Both forms have
the same number of vowel positions, though the boundary moves. -/

def width : Root → Nat
  | .poor => 4
  | _ => 3

def index : Root → Number → Nat
  | .wake,.sg => 1
  | .poor,.sg => 2
  | _,_ => 0

def predicted (r : Root) (n : Number) :=
  B132.acute (index r n) (width r - index r n - 1)

def Supported (n : Number) := n = .sg ∨ n = .pl

theorem available (r : Root) (n : Number) : prepare r n = true ↔ Supported n := by
  unfold Supported
  cases r <;> cases n <;> decide

theorem predicted_cell (r : Root) {n : Number} (h : Supported n) :
    pick (form r n) = some (predicted r n) ∧
    (predicted r n).length = B132.nuclei (stem r n ++ ending n) := by
  rcases h with rfl | rfl <;> cases r <;> exact ⟨rfl,rfl⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | word_exact | The competing whole-word pitches reduce to the predicted index on the marked singular and the unmarked plural.
theorem word_exact (r : Root) (n : Number) (p : Pattern) :
    History r n ∧ Preferred (form r n) p ↔ Supported n ∧ p = predicted r n := by
  rw [← prepare_iff,available,← pick_iff]
  apply and_congr_right
  intro h
  rw [(predicted_cell r h).1,Option.some.injEq,eq_comm]

/-- The general grant really does fire on all four singulars. Its pitch
survives exactly on the two roots outside the list of 6.1.192. -/
theorem priority (r : Root) :
    AccentBases.WithoutAcute ⟨form r .sg,strike (form r .sg) 0⟩ ∧
    (Preferred (form r .sg) (strike (form r .sg) 0) ↔ r = .give ∨ r = .put) := by
  rw [← AccentBases.exactUnaccented.iff_spec,← pick_iff]
  cases r <;> decide

def tone : B132.Tone → B183.Tone
  | .low => .anudatta
  | .udatta => .udatta
  | .svarita => .svarita

structure Input where
  root : Root
  number : Number
  context : Tin.Context := {}

def Eligible (i : Input) := i.context.vedic = false ∧ Supported i.number

def spelling (i : Input) :=
  (Grammar.Phonemes.slpToIAST? (stem i.root i.number ++ ending i.number)).getD ""

def target (i : Input) (p : Pattern) : Tin.Input :=
  let count := match i.number with
    | .sg => SentenceAccent.Number.singular
    | .du => .dual
    | .pl => .plural
  ⟨{key := spelling i,kind := .tin,number := count,person := .third},p.map tone,i.context⟩

def derive (i : Input) :=
  if !i.context.vedic && prepare i.root i.number then
    (pick (form i.root i.number)).toList.map (fun p => (p,target i p))
  else []

def Intrinsic (i : Input) (p : Pattern) (t : Tin.Input) :=
  i.context.vedic = false ∧ History i.root i.number ∧
    Preferred (form i.root i.number) p ∧ t = target i p

theorem derive_iff (i : Input) (p : Pattern) (t : Tin.Input) :
    (p,t) ∈ derive i ↔ Intrinsic i p t := by
  by_cases h : Eligible i
  · have v := h.1
    have a := (available i.root i.number).mpr h.2
    simp [derive,v,a,(predicted_cell i.root h.2).1,Intrinsic,(prepare_iff ..).mp a,
      ← pick_iff,eq_comm]
    rintro rfl
    rfl
  · have e : (!i.context.vedic && prepare i.root i.number) ≠ true := by
      simpa [available,Eligible] using h
    rw [derive,if_neg e]
    simp only [List.not_mem_nil,false_iff,Intrinsic]
    exact fun u => h ⟨u.1,(available ..).mp ((prepare_iff ..).mpr u.2.1)⟩

theorem intrinsic_iff (i : Input) (p : Pattern) (t : Tin.Input) :
    Intrinsic i p t ↔ Eligible i ∧ p = predicted i.root i.number ∧ t = target i p := by
  simp only [Intrinsic,Eligible,← and_assoc]
  constructor
  · rintro ⟨⟨⟨v,h⟩,k⟩,e⟩
    obtain ⟨a,b⟩ := (word_exact ..).mp ⟨h,k⟩
    exact ⟨⟨⟨v,a⟩,b⟩,e⟩
  · rintro ⟨⟨⟨v,a⟩,b⟩,e⟩
    obtain ⟨h,k⟩ := (word_exact ..).mpr ⟨a,b⟩
    exact ⟨⟨⟨v,h⟩,k⟩,e⟩

def intrinsic : Pass Input Pattern Tin.Input where
  accepts := Eligible
  allows := Intrinsic
  run := derive
  checked := derive_iff
  progress := by
    intro i
    constructor
    · intro h
      exact ⟨_,_,(intrinsic_iff ..).mpr ⟨h,rfl,rfl⟩⟩
    · rintro ⟨p,t,a⟩
      exact ((intrinsic_iff ..).mp a).1

/-- Retain the word that actually entered the sentence pass. -/
def voiced : Pass Tin.Input Bool (String × Contour) where
  accepts := Tin.Valid
  allows t b x := x.1 = t.word.key ∧ Tin.Derives t b x.2
  run t := (Tin.generate t).map fun y => (y.1,t.word.key,y.2)
  checked := by
    rintro t b ⟨w,p⟩
    constructor
    · intro h
      obtain ⟨⟨c,q⟩,a,k⟩ := List.mem_map.mp h
      cases k
      exact ⟨rfl,(Tin.certified ..).mp a⟩
    · rintro ⟨e,a⟩
      change w = t.word.key at e
      subst w
      exact List.mem_map.mpr ⟨(b,p),(Tin.certified ..).mpr a,rfl⟩
  progress := by
    intro t
    rw [Tin.progress]
    constructor
    · rintro ⟨b,p,h⟩
      exact ⟨b,(t.word.key,p),rfl,h⟩
    · rintro ⟨b,x,_,h⟩
      exact ⟨b,x.2,h⟩

theorem feeds : intrinsic.Feeds voiced := by
  intro i p t h
  obtain ⟨_,_,rfl⟩ := (intrinsic_iff ..).mp h
  exact ⟨rfl,rfl⟩

def grammar := intrinsic.chain voiced feeds
def verb (i : Input) := target i (predicted i.root i.number)

-- connects: Panini.Certified.AccentBases | Panini.Whole.TinSentence | surface | The winning abhyasta contour enters the full finite-word resolution on that very spelling and number.
theorem surface (i : Input) (w : String) (u : Contour) :
    (w,u) ∈ grammar.outputs i ↔ Eligible i ∧ w = spelling i ∧
      Tin.Reading i.context.analysis ⟨Tin.actual (verb i),(verb i).contour,u⟩ := by
  have e : u ∈ Tin.sentence.outputs (verb i) ↔
      Tin.Reading i.context.analysis ⟨Tin.actual (verb i),(verb i).contour,u⟩ :=
    Tin.surface _ ⟨rfl,rfl⟩ _
  rw [← e,Pass.realizes,Pass.realizes]
  constructor
  · rintro ⟨⟨p,t,b⟩,a,k,h⟩
    obtain ⟨v,rfl,rfl⟩ := (intrinsic_iff i p t).mp a
    exact ⟨v,k,b,h⟩
  · rintro ⟨v,k,b,h⟩
    exact ⟨(predicted i.root i.number,verb i,b),(intrinsic_iff ..).mpr ⟨v,rfl,rfl⟩,k,h⟩

theorem progress (i : Input) :
    Eligible i ↔ ∃ b p, ((predicted i.root i.number,verb i,b),spelling i,p) ∈ grammar.run i := by
  constructor
  · intro h
    obtain ⟨b,p,k⟩ := (Tin.progress (verb i)).mp ⟨rfl,rfl⟩
    exact ⟨b,p,(grammar.checked ..).mpr ⟨(intrinsic_iff ..).mpr ⟨h,rfl,rfl⟩,rfl,k⟩⟩
  · rintro ⟨b,p,k⟩
    exact ((intrinsic_iff ..).mp ((grammar.checked ..).mp k).1).1

/-- The first pass has at most one result. All lists in the second
pass are finite, including the context-dependent agenda. Only the
retain/lower choice can branch, so no recursive search or fuel is used. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 2 := by
  have b (t : Tin.Input) : (Tin.generate t).length ≤ 2 := by
    unfold Tin.generate
    split
    · rw [List.length_map]
      unfold Tin.resolve Tin.choices
      split
      · decide
      · split <;> decide
    · decide
  change ((derive i).flatMap _).length ≤ 2
  unfold derive
  split
  · cases pick (form i.root i.number) with
    | none => simp
    | some p => simpa [voiced] using b (target i p)
  · simp

/-- Lowering erases the unique high. Hence a single observed contour
distinguishes the two treatments even when optional protection is live. -/
theorem audible (i : Input) (b : Bool) (p : Contour)
    (h : ((predicted i.root i.number,verb i,b),spelling i,p) ∈ grammar.run i) :
    (B183.Tone.udatta ∈ p ↔ b = true) ∧
      p.length = B132.nuclei (stem i.root i.number ++ ending i.number) := by
  have a := (grammar.checked ..).mp h
  have s := ((intrinsic_iff ..).mp a.1).1.2
  have e : p = Tin.pitch (verb i).contour b := a.2.2.2.1
  have u : B183.Tone.udatta ∈ (verb i).contour := by
    change B183.Tone.udatta ∈ (predicted i.root i.number).map tone
    exact List.mem_map.mpr ⟨.udatta,by simp [predicted,B132.acute],rfl⟩
  have l : (verb i).contour.length =
      B132.nuclei (stem i.root i.number ++ ending i.number) := by
    change ((predicted i.root i.number).map tone).length = _
    rw [List.length_map,(predicted_cell i.root s).2]
  rw [e]
  cases b <;> simp [Tin.pitch,nighata,u,l,List.mem_replicate]

def afterWord (w : SentenceAccent.Word) : Tin.Context :=
  {prior := [{description := ⟨w,1,[]⟩}]}

def afterYadi (l : SentenceAccent.Link) :=
  afterWord {key := "yadi",kind := .nipata,link := l}

theorem examples :
    grammar.outputs {root := .give,number := .sg} =
      [("dadāti",[.udatta,.anudatta,.anudatta])] ∧
    grammar.outputs {root := .put,number := .pl} =
      [("dadhati",[.udatta,.anudatta,.anudatta])] ∧
    grammar.outputs {root := .wake,number := .sg} =
      [("jāgarti",[.anudatta,.udatta,.anudatta])] ∧
    grammar.outputs {root := .wake,number := .pl} =
      [("jāgrati",[.udatta,.anudatta,.anudatta])] ∧
    grammar.outputs {root := .poor,number := .sg} =
      [("daridrāti",[.anudatta,.anudatta,.udatta,.anudatta])] ∧
    grammar.outputs {root := .poor,number := .pl} =
      [("daridrati",[.udatta,.anudatta,.anudatta,.anudatta])] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs ⟨.wake,.sg,afterYadi .direct⟩ =
      [("jāgarti",[.anudatta,.udatta,.anudatta])] ∧
    grammar.outputs ⟨.wake,.sg,afterYadi .mediated⟩ =
      [("jāgarti",[.anudatta,.anudatta,.anudatta])] ∧
    grammar.outputs {root := .wake,number := .du} = [] ∧
    grammar.outputs ⟨.wake,.sg,{vedic := true}⟩ = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.EndingTone
