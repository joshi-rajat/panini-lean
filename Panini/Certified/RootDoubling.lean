import Panini.RuleExact
import Panini.Certified.RepeatedBase

/-!
# Length, intensive augments and the caṅ copy

Use the [Kāśikā on 7.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/), with numbers of the local edition.
A step tests the whole proposed aṅga or reduplicative syllable at
the time indicated. Independent surrounding material, accent and
downstream combinations are outside the projection. A root label
is a lexical identity. Upstream operations supply effective suffix
classes and markers, reduplication history and constituent boundaries.
A local proposal may be superseded by a later, narrower prescription.
The disambiguation of an actual text is outside these operations.
-/
namespace Panini.Certified.RootDoubling

open Batch.B126 (Phone Form Affix)
open RepeatedBase (Copy Trigger Insertion Extra Attached)

/-! ## The vowel at the end of an aṅga

Use the ordinary two-quantity inventory. A long vowel already has
the required quantity. The vocalic liquids are savarṇa for this
purpose, with ṝ the available long sound. No length is assigned to
a consonant. The specific substitutions of 27–33 can subsequently
take precedence over these proposals.
-/

def stretch (p : Phone) : Option Phone :=
  if p.long then some p else
    match p with
    | .p .a => some .aa
    | .p .i => some .ii
    | .p .u => some .uu
    | .p .«ṛ» | .p .«ḷ» => some .rr
    | _ => none

def LongForm (p t : Phone) : Prop :=
  (p.long = true ∧ t = p) ∨
  (p = .p .a ∧ t = .aa) ∨ (p = .p .i ∧ t = .ii) ∨ (p = .p .u ∧ t = .uu) ∨
  ((p = .p .«ṛ» ∨ p = .p .«ḷ») ∧ t = .rr)

theorem stretch_iff (p t : Phone) : stretch p = some t ↔ LongForm p t := by
  have hd : decode .e 4 = [.e,.o,.ai,.au] := by decide
  cases p with
  | p x => cases x <;> simp [LongForm,stretch,Phone.long,hd,eq_comm]
  | _ => simp [LongForm,stretch,Phone.long,eq_comm]

structure Terminal where
  stem : Form
  suffix : Affix
  sarvadhatuka : Bool
  citation : String
  out : Form

def finalLength (q : Terminal) :=
  (q.stem.getLast? >>= stretch).any fun t => q.out == q.stem.dropLast ++ [t]

def HasLength (q : Terminal) :=
  ∃ init x y, q.stem = init ++ [x] ∧ LongForm x y ∧ q.out = init ++ [y]

private theorem final_iff (q : Terminal) : finalLength q = true ↔ HasLength q := by
  constructor
  · intro h
    cases last : q.stem.getLast? with
    | none => simp [finalLength,last] at h
    | some p =>
      obtain ⟨xs,hx⟩ := List.getLast?_eq_some_iff.mp last
      cases hs : stretch p with
      | none => simp [finalLength,last,hs] at h
      | some t =>
        refine ⟨xs,p,t,hx,(stretch_iff _ _).mp hs,?_⟩
        simp [finalLength,last,hs] at h
        simpa [hx] using h
  · rintro ⟨init,x,y,h,hm,ho⟩
    simp [finalLength,h,(stretch_iff _ _).mpr hm,ho]

def yLength (q : Terminal) :=
  q.suffix.body.head? == some (.p .y) && q.suffix.family != .krt && !q.sarvadhatuka &&
  [Sound.k,.«ṅ»].any q.suffix.markers.contains && finalLength q

def YLength (q : Terminal) :=
  (∃ tail, q.suffix.body = .p .y :: tail) ∧ q.suffix.family ≠ .krt ∧
  q.sarvadhatuka = false ∧ (.k ∈ q.suffix.markers ∨ .«ṅ» ∈ q.suffix.markers) ∧
  HasLength q

private def collect : Terminal :=
  ⟨[.p .c,.p .i],⟨.other,[.k],[.p .y,.p .a]⟩,false,"yak",[.p .c,.ii]⟩

-- coverage: 7.4.25 | exactY | Give the final vowel its long quantity before a y-initial kit or ṅit that is neither kṛt nor sārvadhātuka.
-- reading: 7.4.25 | exactY | Kāśikā carrying the marked y onset and distinguishing both exclusions, before the more specific realization rules. | Current aṅga, suffix body, effective classes and markers, proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactY : RuleExact "7.4.25" yLength YLength := by
  refine ⟨?_,⟨collect,by decide⟩,
    ⟨{collect with suffix := ⟨.krt,[.k],[.p .y,.p .a]⟩, citation := "lyap"},by decide⟩⟩
  intro q
  simp [yLength,YLength,List.head?_eq_some_iff,List.any_cons,final_iff,and_assoc]

def cviLength (q : Terminal) := q.citation == "cvi" && finalLength q

private def sharp : Terminal :=
  ⟨[.p .p,.p .a,.p .«ṭ»,.p .u],⟨.taddhita,[],[]⟩,false,"cvi",[.p .p,.p .a,.p .«ṭ»,.uu]⟩

-- coverage: 7.4.26 | exactCvi | Extend the final vowel length operation to cvi independently of a marked y onset.
-- reading: 7.4.26 | exactCvi | Kāśikā on the entire vowel-final domain before the ṛ and a exceptions at 27 and 32. | Current aṅga, effective suffix identity including elided cvi and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactCvi : RuleExact "7.4.26" cviLength
    (fun q => q.citation = "cvi" ∧ HasLength q) := by
  refine ⟨?_,⟨sharp,by decide⟩,⟨{sharp with out := sharp.stem},by decide⟩⟩
  intro q
  simp [cviLength,final_iff]

/-! ## Final k-marked augments on the intensive copy

Reuse the complete copy, base and augmented reading of 84–87.
The originalVowel of the insertion and the following coda are those
of the single-vowel root at the augment decision. The supplied
realization in base can reflect an independent later grade (as
with nṛt and nart). All earlier material of the copy, including
the effect of 66, is preserved. The marker k remains in the analysis
for the length test at 83, outside the audible part. The u of ruk
is for pronunciation only.

Follow the upadhā reading at 90 as in the
[Laghu-Siddhāntakaumudī](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.90.htm).
The separate extension to other roots containing ṛ such as vṛśc and
pṛcch, and the supplement mentioning marmṛjyate at 91, are independent
vārttikas. The operative triggers here are those of 82.
-/

structure Liquid where
  site : Insertion
  coda : Form

def attach (x : Insertion) (extra : Form) : RepeatedBase.Augmented :=
  ⟨x.copy,.sounds extra,.k,x.base⟩

def augment (q : Liquid) (gate : Bool) (xs : List Form) :=
  gate && (xs.map (attach q.site)).contains q.site.out

theorem augment_iff (q : Liquid) (gate : Bool) (xs : List Form) :
    augment q gate xs = true ↔ gate = true ∧ ∃ x ∈ xs, Attached q.site q.site.base (.sounds x) := by
  have ha (s : Form) : attach q.site s = q.site.out ↔ Attached q.site q.site.base (.sounds s) := by
    unfold Attached attach
    cases q.site.out
    simp [eq_comm,and_assoc,and_left_comm,and_comm]
  simp [augment,List.mem_map,ha]

def medial (q : Liquid) := q.site.originalVowel == .p .«ṛ» &&
  q.coda.length == 1 && q.coda.all Phone.hal

def Penultimate (q : Liquid) := q.site.originalVowel = .p .«ṛ» ∧
  ∃ c, q.coda = [c] ∧ c.hal = true

private theorem medial_iff (q : Liquid) : medial q = true ↔ Penultimate q := by
  cases h : q.coda with
  | nil => simp [medial,Penultimate,h]
  | cons c cs => cases cs <;> simp [medial,Penultimate,h,and_assoc]

def longRi (q : Liquid) :=
  augment q ([Trigger.yan,.yanLuk].contains q.site.trigger && medial q) [[.p .r,.ii]]

private def dance : Liquid :=
  ⟨⟨.yan,"nṛt",[.p .n,.p .a],[.p .n,.p .«ṛ»,.p .t],.p .«ṛ»,
    ⟨[.p .n,.p .a],.sounds [.p .r,.ii],.k,[.p .n,.p .«ṛ»,.p .t]⟩⟩,[.p .t]⟩

-- coverage: 7.4.90 | exactLongRi | Affix rī with marker k to the intensive copy of a root having short ṛ in penultimate position, with or without yaṅ-luk.
-- reading: 7.4.90 | exactLongRi | Laghu-Siddhāntakaumudī on ṛ-upadhā in both environments before 91, apart from the supplemental extension to ṛ elsewhere. | Original vowel and coda, intensive trigger history, copy, base and proposed augmented reading. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.90.htm
theorem exactLongRi : RuleExact "7.4.90" longRi
    (fun q => RepeatedBase.Intensive q.site.trigger ∧ Penultimate q ∧
      Attached q.site q.site.base (.sounds [.p .r,.ii])) := by
  refine ⟨?_,⟨dance,by decide⟩,⟨{dance with coda := [.p .t,.p .s]},by decide⟩⟩
  intro q
  simp [longRi,augment_iff,medial_iff,RepeatedBase.Intensive,and_assoc]

def liquidSounds : List Form := [[.p .r],[.p .r,.p .i],[.p .r,.ii]]

def Three (q : Liquid) :=
  Attached q.site q.site.base (.sounds [.p .r]) ∨
  Attached q.site q.site.base (.sounds [.p .r,.p .i]) ∨
  Attached q.site q.site.base (.sounds [.p .r,.ii])

private theorem three_iff (q : Liquid) (gate : Bool) :
    augment q gate liquidSounds = true ↔ gate = true ∧ Three q := by
  simp [augment_iff,liquidSounds,Three]

def middleChoice (q : Liquid) := augment q (q.site.trigger == .yanLuk && medial q) liquidSounds

private def lukDance : Liquid :=
  {dance with site := {dance.site with
    trigger := .yanLuk, out := attach dance.site [.p .r,.p .i]}}

-- coverage: 7.4.91 | exactMiddle | Under yaṅ-luk permit the k-marked augments r, ri or rī for a root with short penultimate ṛ.
-- reading: 7.4.91 | exactMiddle | Kāśikā on the pronunciation vowel of ruk and the continued availability of rīk by ca, apart from the mṛj supplement. | Original vowel and coda, yaṅ history, copy, current base and proposed augmented reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactMiddle : RuleExact "7.4.91" middleChoice
    (fun q => q.site.trigger = .yanLuk ∧ Penultimate q ∧ Three q) := by
  refine ⟨?_,⟨lukDance,by decide⟩,⟨dance,by decide⟩⟩
  intro q
  simp [middleChoice,three_iff,medial_iff,and_assoc]

def finalChoice (q : Liquid) := augment q
  (q.site.trigger == .yanLuk && q.site.originalVowel == .p .«ṛ» && q.coda.isEmpty) liquidSounds

private def doer : Liquid :=
  ⟨⟨.yanLuk,"kṛ",[.p .c,.p .a],[.p .k,.p .a,.p .r],.p .«ṛ»,
    ⟨[.p .c,.p .a],.sounds [.p .r],.k,[.p .k,.p .a,.p .r]⟩⟩,[]⟩

-- coverage: 7.4.92 | exactFinal | Extend all three k-marked augments to the copy of a short ṛ-final root under yaṅ-luk.
-- reading: 7.4.92 | exactFinal | Kāśikā on the t qualification testing the root's vowel length and excluding the long vowel of kirati. | Original root vowel and coda, trigger, copy and effective base, proposed augmented reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactFinal : RuleExact "7.4.92" finalChoice
    (fun q => q.site.trigger = .yanLuk ∧ q.site.originalVowel = .p .«ṛ» ∧
      q.coda = [] ∧ Three q) := by
  refine ⟨?_,⟨doer,by decide⟩,
    ⟨{doer with site := {doer.site with root := "kṝ", originalVowel := .rr}},by decide⟩⟩
  intro q
  simp [finalChoice,three_iff,and_assoc]

theorem position_exclusion (q : Liquid) (h : middleChoice q = true) :
    finalChoice q = false := by
  obtain ⟨_,⟨_,c,hc,_⟩,_⟩ := exactMiddle.iff_spec q |>.mp h
  simp [finalChoice,augment,hc]

/-! ## The ṇi + caṅ environment

We use the reading of [Nyāsa at 93](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.93.htm).
Test the *first* root syllable. A consonant cluster in the onset
is allowed (kṣaṇ), but the light second syllable of jāgara cannot
rescue the heavy first. For 94 one must additionally check the
copy's own vowel against the onset of that same root (bhrāj).

The base field contains the sounds directly after the reduced
copy through the end of the radical at the point of the operation.
The copy now ends in its vowel. A niCan trigger represents the
ordered pair ṇi followed by caṅ, as distinct from plain caṅ.
The history lists the actual losses in the underlying base for this
formation. An entry for a multi-segment loss includes all its sounds
as in the ṭi deletion in dṛṣad. Loss of another ṇi, e.g. in a second
causative, is tested separately.
-/

def cluster : Form → Bool
  | x :: y :: _ => x.hal && y.hal
  | _ => false

def Cluster (xs : Form) := ∃ x y t, xs = x :: y :: t ∧ x.hal = true ∧ y.hal = true

theorem cluster_iff (xs : Form) : cluster xs = true ↔ Cluster xs := by
  cases xs with
  | nil => simp [cluster,Cluster]
  | cons x xs => cases xs <;> simp [cluster,Cluster,and_assoc]

def light : Form → Bool
  | [] => false
  | x :: xs => if x.hal then light xs else x.short && !cluster xs

def Light (xs : Form) :=
  ∃ onset v tail, xs = onset ++ v :: tail ∧ (∀ p ∈ onset, p.hal = true) ∧
    v.short = true ∧ ¬ Cluster tail

private theorem nonhal (v : Phone) : v.short = true → v.hal = false := by
  cases v with
  | p x => cases x <;> decide
  | _ => decide

theorem light_iff (xs : Form) : light xs = true ↔ Light xs := by
  induction xs with
  | nil =>
    constructor
    · simp [light]
    · rintro ⟨on,v,tail,h,_⟩
      cases on <;> simp at h
  | cons p ps ih =>
    constructor
    · intro h
      by_cases hp : p.hal = true
      · simp [light,hp,ih] at h
        obtain ⟨on,v,t,rfl,hs,hv,ht⟩ := h
        exact ⟨p :: on,v,t,rfl, by simpa [hp] using hs,hv,ht⟩
      · simp [light,hp,← Bool.not_eq_true,cluster_iff] at h
        exact ⟨[],p,ps,rfl,by simp,h⟩
    · rintro ⟨on,v,tail,he,hs,hv,ht⟩
      cases on with
      | nil =>
        simp at he
        obtain ⟨rfl,rfl⟩ := he
        simp [light,nonhal _ hv,hv,← Bool.not_eq_true,cluster_iff,ht]
      | cons x on =>
        simp at he hs
        obtain ⟨rfl,rfl⟩ := he
        rw [light,if_pos hs.1,ih]
        exact ⟨on,v,tail,rfl,hs.2,hv,ht⟩

inductive Loss where
  | ni
  | material (sounds : Form)

def ak (p : Phone) := (decode .a 2).contains p.radical

def lostAk : Loss → Bool
  | .ni => false
  | .material xs => xs.any ak

structure Stage where
  current : Copy
  losses : List Loss := []

def domain (s : Stage) :=
  s.current.trigger == .niCan && light s.current.base && !s.losses.any lostAk

def Domain (s : Stage) :=
  s.current.trigger = .niCan ∧ Light s.current.base ∧
  ∀ seq, Loss.material seq ∈ s.losses → ∀ p ∈ seq, p.radical ∉ decode .a 2

theorem domain_iff (s : Stage) : domain s = true ↔ Domain s := by
  simp [domain,Domain,light_iff,← Bool.not_eq_true,List.any_eq_true,and_assoc]
  intro _ _
  constructor
  · intro h seq hseq p hp
    have hn := h (.material seq) hseq
    simp [lostAk,List.any_eq_true,ak] at hn
    exact hn p hp
  · intro h loss hl
    cases loss with
    | ni => simp [lostAk]
    | material seq => simpa [lostAk,List.any_eq_true,ak] using h seq hl

/-- The atideśa transfers precisely the san copy operations 79–81
on this reading. It changes only the trigger seen by those operations.
In particular it cannot simulate a prior is substitution and thereby
invoke copy loss at 58. If none of the three license a result there
is no contribution here. 94 can still operate independently. -/
def forSan (q : Copy) := {q with trigger := .san}

def transfer (s : Stage) :=
  let c := forSan s.current
  domain s && (RepeatedBase.sanA c || RepeatedBase.sanU c || RepeatedBase.sixSan c)

def Transferred (s : Stage) := Domain s ∧
  (RepeatedBase.SanASpec (forSan s.current) ∨ RepeatedBase.SanUSpec (forSan s.current) ∨
   RepeatedBase.SixSanSpec (forSan s.current))

private def cook : Stage :=
  {current := {
    trigger := .niCan,root := "pac",form := [.p .p,.p .a],
    base := [.p .p,.p .a,.p .c], out := [.p .p,.p .i]}}

-- coverage: 7.4.93 | exactTransfer | Apply the san copy operations including the six-root option in ṇi plus caṅ with a light root syllable and no qualifying ak loss.
-- reading: 7.4.93 | exactTransfer | Nyāsa on the full transfer of 79–81, cluster onsets, the first root syllable and deletion of ṇi distinct from other ak losses. | Copy and following root sounds, root identity, trigger history, deleted segments and proposed new copy. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.93.htm
theorem exactTransfer : RuleExact "7.4.93" transfer Transferred := by
  refine ⟨?_,⟨cook,by decide⟩,⟨{cook with losses := [.material [.p .a]]},by decide⟩⟩
  intro s
  simp [transfer,Transferred,domain_iff,RepeatedBase.exactSanA.iff_spec,
    RepeatedBase.exactSanU.iff_spec,RepeatedBase.exactSixSan.iff_spec,or_assoc]

def longCopy (s : Stage) :=
  domain s && !cluster s.current.base && s.current.form.getLast?.any fun p =>
    p.short && (stretch p).any fun t => s.current.out == s.current.form.dropLast ++ [t]

def LongCopy (s : Stage) := Domain s ∧ ¬ Cluster s.current.base ∧
  ∃ init v w, s.current.form = init ++ [v] ∧ v.short = true ∧
    LongForm v w ∧ s.current.out = init ++ [w]

private def second (s : Stage) (ys : Form) :=
  {s with current := {s.current with form := s.current.out, out := ys}}

-- coverage: 7.4.94 | exactLongCopy | Lengthen the light copy vowel in the same ṇi plus caṅ environment with a light following root syllable.
-- reading: 7.4.94 | exactLongCopy | Kāśikā and Bālamanoramā carry the environment of 93 independently of an actual san substitution and exclude a copy heavy by position. | Trigger, deletion history, effective copy and base sounds, proposed new copy. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.94.htm
theorem exactLongCopy : RuleExact "7.4.94" longCopy LongCopy := by
  refine ⟨?_,⟨second cook [.p .p,.ii],by decide⟩,⟨cook,by decide⟩⟩
  intro s
  simp only [longCopy,LongCopy,Bool.and_eq_true,Bool.not_eq_true',domain_iff,
    Bool.eq_false_iff,Ne,cluster_iff,and_assoc]
  constructor
  · rintro ⟨d,hc,h⟩
    cases last : s.current.form.getLast? with
    | none => simp [last] at h
    | some p =>
      obtain ⟨xs,hx⟩ := List.getLast?_eq_some_iff.mp last
      cases hs : stretch p with
      | none => simp [last,hs] at h
      | some t =>
        simp [last,hs] at h
        exact ⟨d,hc,xs,p,t,hx,h.1,(stretch_iff _ _).mp hs,by simpa [hx] using h.2⟩
  · rintro ⟨d,hc,init,v,w,h,hv,hm,ho⟩
    exact ⟨d,hc,by simp [h,(stretch_iff _ _).mpr hm,hv,ho]⟩

private def flow : Stage :=
  {current := {
    trigger := .niCan,root := "sravati",form := [.p .s,.p .u],
    base := [.p .s,.p .r,.p .a,.p .v], out := [.p .s,.p .i]}}

example : transfer flow = true ∧ transfer {flow with current :=
    {flow.current with out := [.p .s,.p .u]}} = true ∧
    longCopy (second flow [.p .s,.ii]) = false := by decide

example : transfer {cook with losses := [.ni]} = true ∧
    transfer {cook with losses := [.material [.p .a,.p .d]]} = false ∧
    transfer {cook with current := {cook.current with trigger := .can}} = false ∧
    light [.p .j,.aa,.p .g,.p .a,.p .r] = false ∧
    light [.p .k,.p .«ṣ»,.p .a,.p .«ṇ»] = true ∧
    light [.p .t,.p .a,.p .k,.p .«ṣ»] = false := by decide

/-! ## Specific ṇi + caṅ forms

These clauses retain the derivational pair, independently of the
shortness and loss checks of 93. In particular veṣṭ and ceṣṭ have
a heavy vowel. Their shortened copies already have i. The curādi
entry gaṇa in counting loses final a before ṇi. Use the lexical
readings in the sūtras, dṝ and stṝ with long vowels at 95.
-/

def options (keys : List String) (vowels : Form) (q : Copy) :=
  q.trigger == .niCan && keys.contains q.root && q.form.getLast?.any Phone.vowel &&
    (vowels.map fun v => q.form.dropLast ++ [v]).contains q.out

def Replaced (q : Copy) (v : Phone) :=
  ∃ p, p.vowel = true ∧ RepeatedBase.FinalEdit q p [v]

private theorem options_iff (keys : List String) (vowels : Form) (q : Copy) :
    options keys vowels q = true ↔ q.trigger = .niCan ∧ q.root ∈ keys ∧
    ∃ v ∈ vowels, Replaced q v := by
  simp only [options,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_map,
    Replaced,RepeatedBase.FinalEdit,and_assoc]
  constructor
  · rintro ⟨ht,hk,h,⟨v,hv,he⟩⟩
    cases last : q.form.getLast? with
    | none => simp [last] at h
    | some p =>
      obtain ⟨init,hi⟩ := List.getLast?_eq_some_iff.mp last
      exact ⟨ht,hk,v,hv,p,by simpa [last] using h,init,hi,by simpa [hi] using he.symm⟩
  · rintro ⟨ht,hk,v,hv,p,hp,init,hi,ho⟩
    exact ⟨ht,hk,by simp [hi,hp],v,hv,by simp [hi,ho]⟩

def seven := options ["smṛ","dṝ","tvar","prath","mrad","stṝ","spaś"] [.p .a]

def Seven (q : Copy) := q.trigger = .niCan ∧
  (q.root = "smṛ" ∨ q.root = "dṝ" ∨ q.root = "tvar" ∨ q.root = "prath" ∨
   q.root = "mrad" ∨ q.root = "stṝ" ∨ q.root = "spaś") ∧ Replaced q (.p .a)

private def split : Copy :=
  {trigger := .niCan,root := "dṝ",form := [.p .d,.p .a],
   base := [.p .d,.p .a,.p .r],out := [.p .d,.p .a]}

-- coverage: 7.4.95 | exactSeven | Require final short a on the reduced copy of the seven specified roots before ṇi plus caṅ.
-- reading: 7.4.95 | exactSeven | Kāśikā on the t qualification, superseding both san-like i and the lengthening of 94. | Lexical identity, trigger history, current copy and proposed final copy. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactSeven : RuleExact "7.4.95" seven Seven := by
  refine ⟨?_,⟨split,by decide⟩,⟨{split with out := [.p .d,.aa]},by decide⟩⟩
  intro q
  simp [seven,options_iff,Seven]

def wrapping (q : Copy) := q.form.getLast? == some (.p .i) &&
  options ["veṣṭ","ceṣṭ"] [.p .a,.p .i] q

def Wrapping (q : Copy) := q.trigger = .niCan ∧
  (q.root = "veṣṭ" ∨ q.root = "ceṣṭ") ∧
  (RepeatedBase.FinalEdit q (.p .i) [.p .a] ∨ RepeatedBase.FinalEdit q (.p .i) [.p .i])

private def wrap : Copy :=
  {trigger := .niCan,root := "veṣṭ",form := [.p .v,.p .i],out := [.p .v,.p .a]}

-- coverage: 7.4.96 | exactWrap | After ordinary copy shortening for veṣṭ and ceṣṭ in ṇi plus caṅ, allow short a or the unchanged short i.
-- reading: 7.4.96 | exactWrap | Kāśikā and Nyāsa on the independent option in the absence of a light root syllable. | Root identity, trigger history, copy after shortening and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.96.htm
theorem exactWrap : RuleExact "7.4.96" wrapping Wrapping := by
  refine ⟨?_,⟨wrap,by decide⟩,⟨{wrap with out := [.p .v,.ii]},by decide⟩⟩
  intro q
  have hv : (Phone.p .i).vowel = true := by decide
  simp [wrapping,options_iff,Wrapping,Replaced,RepeatedBase.FinalEdit,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨init,hi⟩,ht,hk,ho⟩
    refine ⟨ht,hk,?_⟩
    rcases ho with (⟨p,_,pre,hp,ho⟩|⟨p,_,pre,hp,ho⟩)
    · have he : q.form.getLast? = some p := by simp [hp]
      simp [hi] at he
      exact Or.inl ⟨pre,by rw [hp,he],ho⟩
    · have he : q.form.getLast? = some p := by simp [hp]
      simp [hi] at he
      exact Or.inr ⟨pre,by rw [hp,he],ho⟩
  · rintro ⟨ht,hk,(⟨init,hi,ho⟩ | ⟨init,hi,ho⟩)⟩ <;>
      simp [hi,ht,hk,ho,hv]

def count := options ["gaṇa"] [.ii,.p .a]

private def counted : Copy :=
  {trigger := .niCan,root := "gaṇa",form := [.p .j,.p .a],
   base := [.p .g,.p .a,.p .«ṇ»],out := [.p .j,.ii]}

-- coverage: 7.4.97 | exactCount | For gaṇa in counting before ṇi plus caṅ permit jī or ja on the ordinary palatalized copy.
-- reading: 7.4.97 | exactCount | Kāśikā carrying short a by ca and adding ī, with Nyāsa on the exceptional status despite the prior loss of a. | Lexical gaṇa entry, trigger history, reduced copy and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.97.htm
theorem exactCount : RuleExact "7.4.97" count
    (fun q => q.trigger = .niCan ∧ q.root = "gaṇa" ∧
      (Replaced q .ii ∨ Replaced q (.p .a))) := by
  refine ⟨?_,⟨counted,by decide⟩,⟨{counted with out := [.p .j,.p .i]},by decide⟩⟩
  intro q
  simp [count,options_iff]

example : count {counted with out := counted.form} = true ∧
    transfer ⟨counted,[.material [.p .a]]⟩ = false ∧
    wrapping {wrap with out := wrap.form} = true := by decide

/-! ## A perfect in the Nigama

Take the named nipātana of the Siddhāntakaumudī and Kāśikā on
[7.4.74](https://sanskritvidya.com/panini/7/4/74). The input root
is ṣūṅ in giving birth as identified by Nyāsa. The prescription
gives parasmaipada, vuk and a in the copy together, yielding sasūva.
This lexical prescription concerns the cited form of the specific
root. Nyāsa additionally reads
iti as gathering other irregular formations by analogy. That wider
interpretation is outside this reading.
-/

inductive Person where
  | third | second | first
  deriving DecidableEq

inductive Number where
  | one | two | many
  deriving DecidableEq

inductive Voice where
  | parasmai | atmane
  deriving DecidableEq

structure Perfect where
  nigama : Bool
  root : String
  radical : Form
  trigger : Trigger
  person : Person
  number : Number
  voice : Voice
  copy : Form
  out : Form

def birth (q : Perfect) :=
  let syllable := q.radical.take 1 ++ [.p .a]
  let augmented := q.radical ++ [.p .v]
  q.nigama && q.root == "ṣūṅ" && q.radical == [.p .s,.uu] &&
  q.trigger == .lit && q.person == .third && q.number == .one &&
  q.voice == .parasmai && q.copy == syllable && q.out == syllable ++ augmented ++ [.p .a]

def Birth (q : Perfect) :=
  q.nigama = true ∧ q.root = "ṣūṅ" ∧ q.radical = [.p .s,.uu] ∧
  q.trigger = .lit ∧ q.person = .third ∧ q.number = .one ∧
  q.voice = .parasmai ∧ q.copy = [.p .s,.p .a] ∧
  q.out = [.p .s,.p .a,.p .s,.uu,.p .v,.p .a]

private def born : Perfect :=
  ⟨true,"ṣūṅ",[.p .s,.uu],.lit,.third,.one,.parasmai,[.p .s,.p .a],
   [.p .s,.p .a,.p .s,.uu,.p .v,.p .a]⟩

-- coverage: 7.4.74 | exactBirth | Derive the Nigama perfect sasūva of ṣūṅ with parasmaipada, vuk and a in the copy.
-- reading: 7.4.74 | exactBirth | Siddhāntakaumudī on the named third singular nipātana. The wider analogy from iti in Nyāsa is a separate interpretation. | Nigama register, lexical root and radical, tense and person-number slot, proposed voice, copy and word. | https://sanskritvidya.com/panini/7/4/74
theorem exactBirth : RuleExact "7.4.74" birth Birth := by
  refine ⟨?_,⟨born,by decide⟩,⟨{born with nigama := false},by decide⟩⟩
  intro q
  by_cases h : q.radical = [.p .s,.uu] <;> simp [birth,Birth,h,and_assoc]

example : birth {born with voice := .atmane} = false ∧
    birth {born with out := [.p .s,.p .a,.p .s,.uu,.p .a]} = false := by decide

/-! ## The eighteen named Vedic nipātanas

Follow the [Siddhāntakaumudī on 65](https://sanskritvidya.com/panini/7/4/65)
on the enumeration as eighteen and the generalization from sip
in alarṣi. For the morphology of individual citations compare
[Kāśikā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.65.htm).
Use the spellings of our sūtrapāṭha, notably tetikte and sarīsṛpatam.
Classify the irregular **citation** with its derivation. The input
is a lexical entry and the proposed result includes the formative,
slot and actual unaccented word. The śatṛ forms are cited at the stem
unless a particular inflection is itself part of the citation.
External sandhi, other inflections of the resulting participles and
the force as jñāpaka for other rules are independent.

Two contextual degrees of freedom are important. For iyarti,
the part following the copy belongs to the independently analyzed
laṭ form. For syand the preverb can vary. Its spelling at this
boundary is supplied including any sandhi already analyzed on it.
For phaṇ and gam the āṅ of the citation is fixed instead. The two
dhṛ readings group the dhṛṅ roots on the one hand, and the cognate
causatives called dhārayati on the other.
The further use of iti as an open analogical principle in Nyāsa
(e.g. galagarti) is outside the enumerative reading.
-/

inductive Entry where
  | dhrng | dharayati | bhu | tij | iyarti | phan | syand | kr | krand
  | bhr | dhvr | dyut | tarati | srp | vrj | mrj | gam | other (name : String)
  deriving DecidableEq

inductive Redup where
  | slu | yanLuk | ang | lit | other
  deriving DecidableEq

inductive Shape where
  | latTip | latSip | lotTu | latTa | lat | satr | satrJas | satrNgas | satrAm
  | lungTip | litNal | other
  deriving DecidableEq

structure Citation where
  source : Redup
  slot : Shape
  word : String
  deriving DecidableEq

structure Reading where
  vedic : Bool
  entry : Entry
  out : Citation
  preverb : String := ""
  latAfterCopy : String := ""

private def join (r : Redup) (s : Shape) (base copy augment : String)
    (prev : String := "") : Citation :=
  ⟨r,s,prev ++ copy ++ augment ++ base⟩

def catalogue (q : Reading) : List Citation :=
  if q.vedic then
    match q.entry with
    | .dhrng | .dharayati =>
      [Redup.slu,.yanLuk].flatMap fun r =>
        [join r .latTip "dharti" "dā" "", join r .latTip "dharti" "da" "r",
         join r .latSip "dharṣi" "da" "r"]
    | .bhu => [join .yanLuk .lotTu "bhūtu" "bo" ""]
    | .tij => [join .yanLuk .latTa "tikte" "te" ""]
    | .iyarti => [join .slu .lat q.latAfterCopy "al" ""]
    | .phan => [join .yanLuk .satr "phaṇat" "pa" "nī" "ā"]
    | .syand => [join .yanLuk .satr "ṣyadat" "sa" "ni" q.preverb]
    | .kr => [join .yanLuk .satr "krat" "ka" "ri"]
    | .krand => [join .ang .lungTip "kradat" "ka" "ni"]
    | .bhr => [join .yanLuk .satr "bhrat" "bha" "ri"]
    | .dhvr => [join .yanLuk .satrJas "dhvataḥ" "da" "vi"]
    | .dyut => [join .yanLuk .satr "dyutat" "da" "vi"]
    | .tarati => [join .slu .satrNgas "trataḥ" "ta" "ri"]
    | .srp => [join .slu .satrAm "sṛpatam" "sa" "rī"]
    | .vrj => [join .slu .satr "vṛjat" "va" "rī"]
    | .mrj => [join .lit .litNal "mṛjya" "ma" "r"]
    | .gam => [join .slu .latTip "ganti" "ga" "nī" "ā"]
    | .other _ => []
  else []

def named (q : Reading) := (catalogue q).contains q.out

def Named (q : Reading) := q.vedic = true ∧
  match q.entry with
  | .dhrng | .dharayati =>
      (q.out.source = .slu ∨ q.out.source = .yanLuk) ∧
      ((q.out.slot = .latTip ∧ (q.out.word = "dādharti" ∨ q.out.word = "dardharti")) ∨
       (q.out.slot = .latSip ∧ q.out.word = "dardharṣi"))
  | .bhu => q.out = ⟨.yanLuk,.lotTu,"bobhūtu"⟩
  | .tij => q.out = ⟨.yanLuk,.latTa,"tetikte"⟩
  | .iyarti => q.out = ⟨.slu,.lat,"al" ++ q.latAfterCopy⟩
  | .phan => q.out = ⟨.yanLuk,.satr,"āpanīphaṇat"⟩
  | .syand => q.out = ⟨.yanLuk,.satr,q.preverb ++ "saniṣyadat"⟩
  | .kr => q.out = ⟨.yanLuk,.satr,"karikrat"⟩
  | .krand => q.out = ⟨.ang,.lungTip,"kanikradat"⟩
  | .bhr => q.out = ⟨.yanLuk,.satr,"bharibhrat"⟩
  | .dhvr => q.out = ⟨.yanLuk,.satrJas,"davidhvataḥ"⟩
  | .dyut => q.out = ⟨.yanLuk,.satr,"davidyutat"⟩
  | .tarati => q.out = ⟨.slu,.satrNgas,"taritrataḥ"⟩
  | .srp => q.out = ⟨.slu,.satrAm,"sarīsṛpatam"⟩
  | .vrj => q.out = ⟨.slu,.satr,"varīvṛjat"⟩
  | .mrj => q.out = ⟨.lit,.litNal,"marmṛjya"⟩
  | .gam => q.out = ⟨.slu,.latTip,"āganīganti"⟩
  | .other _ => False

private def flowing : Reading :=
  {vedic := true, entry := .syand, preverb := "saṃ", out := ⟨.yanLuk,.satr,"saṃsaniṣyadat"⟩}

-- coverage: 7.4.65 | exactCitations | Construct the eighteen cited Vedic irregular reduplications including both first-group histories and variable laṭ and preverb contexts.
-- reading: 7.4.65 | exactCitations | Siddhāntakaumudī enumerative reading with Kāśikā on the individual forms and the syand prefix. The open iti analogy of Nyāsa is a different reading. | Vedic register and lexical source, preverb for syand, independent post-copy laṭ material for iyarti, proposed construction and citation. | https://sanskritvidya.com/panini/7/4/65
theorem exactCitations : RuleExact "7.4.65" named Named := by
  refine ⟨?_,⟨flowing,by decide⟩,⟨{flowing with vedic := false},by decide⟩⟩
  intro q
  cases hv : q.vedic
  · simp [named,catalogue,Named,hv]
  cases he : q.entry <;>
    simp [named,catalogue,Named,hv,he,join,String.append_assoc] <;> try rfl

  all_goals
    cases q.out
    simp [or_and_right,and_or_left,and_assoc,or_assoc,or_left_comm,or_comm]

example : named {flowing with preverb := "ā", out := ⟨.yanLuk,.satr,"āsaniṣyadat"⟩} = true ∧
    named {flowing with out := ⟨.yanLuk,.satr,"saṃsanīṣyadat"⟩} = false ∧
    named {
      vedic := true, entry := .iyarti, latAfterCopy := "arṣi",
      out := ⟨.slu,.lat,"alarṣi"⟩} = true ∧
    named {
      vedic := true, entry := .iyarti, latAfterCopy := "arti",
      out := ⟨.slu,.lat,"alarti"⟩} = true := by decide

/-- At the exceptional roots the two general caṅ operations
cannot introduce an extra long-vowel alternative. -/
theorem sevenBlocksLength (s : Stage) (h : seven s.current = true) :
    longCopy s = false := by
  obtain ⟨_,_,p,_,init,hp,hout⟩ := (exactSeven.iff_spec _).mp h
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,xs,v,w,hv,_,hw,hwout⟩ := (exactLongCopy.iff_spec _).mp yes
  have he : v = p := by
    have t : s.current.form.getLast? = some p := by simp [hp]
    simpa [hv] using t
  subst v
  have hb : xs = init := List.append_cancel_right (hv.symm.trans hp)
  subst xs
  have ew : w = .p .a := by simpa using hwout.symm.trans hout
  rw [ew] at hw
  have hshort : (Phone.p .a).long = false := by decide
  simp [LongForm] at hw
  obtain ⟨hl,rfl⟩ := hw
  simp [hl] at hshort

end Panini.Certified.RootDoubling
