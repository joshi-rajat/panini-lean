import Panini.Certified.Technical
import Panini.Certified.Declension
import Panini.Certified.ConsonantChoice
import Panini.Whole.HiMarks
import Panini.Whole.Pass

/-!
# Which part of tu or hi survives tātaṅ?

The Kāśikā on 7.1.35 contrasts jīvatād bhavān with jīvatāt tvam
and also gives jīvatu bhavān and jīva tvam. The Nyāsa explains why
only **unreplaced** hi is eligible for luk. On 1.1.53 the ṅ of
tātaṅ has another office, so the usual restriction of a many-sound
ṅit to the final segment gives way to whole replacement.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.173.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm

Take the ordinary parasmaipada loṭ branch of āśis. Assume an already
formed, stable short-a stem, no intervening augment, and one of the two
singular subject readings in immediate contact. The subject supplies
both the agreement cell and the next sound. The result is the verb in
SLP1 at this boundary. No subject inflection, stem generation, grade
blocking, other mood, Vedic variant, pause or accent is inferred.

A supplied analysis of the optional prescription identifies the
tu-hyoḥ occurrence in its case and dependency graph and records the
substitute with its it annotation. Missing or corrupt evidence excludes
only the extra derivation in this interface. The ordinary realization
is independently available. The raw strings alone cannot establish
the identity of the prescription.
-/

namespace Panini.Whole.TargetChoice

open Batch Certified
open B004 (Citation bare pronounced)
open Technical (Form)

inductive Subject where
  | bhavan | tvam
  deriving DecidableEq

structure Input where
  beforeA : Form
  subject : Subject
  sense : Mood.Sense
  good : Bool
  attained : Bool
  target : Technical.Genitive
  citation : Citation

def stem (i : Input) := i.beforeA ++ ['a']

def possible (i : Input) :=
  Mood.run .direct Mood.blessing (Mood.two .ling .lot)
    {proposed := .lot, sense := i.sense, good := i.good, attained := i.attained}

def Wish (i : Input) : Prop :=
  i.sense = .desire ∧ i.good = true ∧ i.attained = false

theorem possible_iff (i : Input) : possible i = true ↔ Wish i := by
  rw [possible,Mood.exactBenediction.iff_spec]
  simp [Mood.Benediction,Mood.Blessing,Mood.Verb,Wish]

/-- The graph can contain unrelated genitives. Use the very occurrence
that names the two endings. The citation test preserves the marker. -/
def offered (i : Input) :=
  Technical.genRun i.target && i.citation == Technical.tatang

def Evidence (i : Input) : Prop :=
  (i.target.proposed,.gen) ∈ i.target.mentions ∧
  (∀ g, (i.target.proposed,g) ∉ i.target.bindings) ∧
  i.citation = [.said 't',.said 'A',.said 't',.marked 'N']

theorem offered_iff (i : Input) : offered i = true ↔ Evidence i := by
  rw [offered,Bool.and_eq_true,Technical.exactGenitive.iff_spec,beq_iff_eq,
    Technical.genSpec,and_assoc]
  rfl

/-- Two rival spans of the *same* independent genitive. An ordinary
ṅit can keep a prefix even with a many-sound replacement. For a single
sound without that force the ordinary final prescription applies. -/
def place (old : Form) (c : Citation) : Form :=
  let body := pronounced c
  let last := old.dropLast ++ body
  let narrow : Technical.Edit := ⟨.independent,old,c,last⟩
  if Technical.ngRun narrow then last
  else if Technical.entireRun ⟨.independent,old,c,body⟩ then body
  else if Technical.finalRun narrow then last else []

theorem marked_extent (old : Form) (hne : old ≠ []) (c : Citation)
    (hm : B004.UnitSound.marked 'N' ∈ c) :
    place old c =
      if c = Technical.tatang then ['t','A','t'] else old.dropLast ++ pronounced c := by
  have last : Technical.Last ⟨.independent,old,c,old.dropLast ++ pronounced c⟩ :=
    ⟨_,old.getLast hne,(List.dropLast_concat_getLast hne).symm,rfl⟩
  have start : ∃ x r, old = x :: r := by
    cases old with
    | nil => contradiction
    | cons x r => exact ⟨x,r,rfl⟩
  have ng : Technical.ngRun ⟨.independent,old,c,old.dropLast ++ pronounced c⟩ = true
      ↔ c ≠ Technical.tatang := by
    rw [Technical.exactNgit.iff_spec]
    simp only [Technical.ngSpec,Technical.Ng,hm,last,true_and,and_true]
  simp only [place,ng]
  by_cases he : c = Technical.tatang
  · subst c
    have all : Technical.entireRun
        ⟨.independent,old,Technical.tatang,pronounced Technical.tatang⟩ = true := by
      apply (Technical.exactEntire.iff_spec _).mpr
      exact ⟨start,fun h => h.2 rfl,.inl ⟨'t','A',['t'],rfl⟩,rfl⟩
    simp only [ne_eq,not_true_eq_false,if_false,if_true,all]
    rfl
  · simp [he]

def cell (s : Subject) : AgreementEndings.Cell :=
  ⟨.lot,.para,if s = .bhavan then .prathama else .madhyama,.sg⟩

/-- The ti of tip and the si of sip are supplied after it loss.
In the former only the terminal i changes. In the latter hi occupies
the whole slot and has the apit marking of 3.4.87. -/
def initial (s : Subject) : Form :=
  if AgreementEndings.editRun .toU ⟨cell s,[.t,.u]⟩ then
    place ['t','i'] (bare "u")
  else if AgreementEndings.test (AgreementEndings.markActions .hi)
      ⟨cell s,Directive.hi false⟩ then
    place ['s','i'] (bare "hi")
  else []

def original : Subject → Form
  | .bhavan => ['t','u']
  | .tvam => ['h','i']

theorem initial_eq (s : Subject) : initial s = original s := by
  have u : AgreementEndings.editRun .toU ⟨cell s,[.t,.u]⟩ = true ↔ s = .bhavan := by
    rw [AgreementEndings.exactU.iff_spec]
    cases s <;> simp [AgreementEndings.editSpec,AgreementEndings.scope,
      AgreementEndings.licensed,cell] <;> rfl
  have hi : AgreementEndings.test (AgreementEndings.markActions .hi)
      ⟨cell s,Directive.hi false⟩ = true ↔ s = .tvam := by
    rw [AgreementEndings.exactHi.iff_spec]
    cases s <;> simp [AgreementEndings.markSpec,AgreementEndings.IsLot,cell,Directive.hi]
  simp only [initial,u,hi]
  cases s with
  | bhavan =>
    have f : Technical.finalRun ⟨.independent,['t','i'],bare "u",['t','u']⟩ = true := by
      apply (Technical.exactFinal.iff_spec _).mpr
      refine ⟨rfl, (Technical.one_iff _).mp rfl, ['t'],'i',rfl,rfl⟩
    change (if Technical.finalRun ⟨.independent,['t','i'],bare "u",['t','u']⟩
      then ['t','u'] else []) = ['t','u']
    rw [if_pos f]
  | tvam =>
    have f : Technical.entireRun ⟨.independent,['s','i'],bare "hi",['h','i']⟩ = true := by
      apply (Technical.exactEntire.iff_spec _).mpr
      exact ⟨⟨'s',['i'],rfl⟩,(Technical.entire_iff _ |>.mp rfl).1,
        .inl ⟨'h','i',[],rfl⟩,rfl⟩
    change (if Technical.entireRun ⟨.independent,['s','i'],bare "hi",['h','i']⟩
      then ['h','i'] else []) = ['h','i']
    rw [if_pos f]

def tat : Form := ['t','A','t']

theorem tat_extent (s : Subject) :
    place (initial s) Technical.tatang = tat := by
  have ne : initial s ≠ [] := by rw [initial_eq]; cases s <;> decide
  rw [marked_extent _ ne _ (by decide),if_pos rfl]
  rfl

inductive Path where
  | ordinary | changed
  deriving DecidableEq

def choices (i : Input) : List (Path × Form) :=
  if possible i then
    let old := initial i.subject
    let name := String.mk old
    let keep := Declension.blessing ⟨.benediction,name,name⟩
    let edit := Declension.blessing ⟨.benediction,name,"tātaṅ"⟩
    (if keep then [(.ordinary,old)] else []) ++
      (if edit && offered i then [(.changed,place old i.citation)] else [])
  else []

def Selected (i : Input) (p : Path) (xs : Form) : Prop :=
  Wish i ∧ ((p = .ordinary ∧ xs = original i.subject) ∨
    (p = .changed ∧ Evidence i ∧ xs = tat))

theorem choices_eq (i : Input) :
    choices i = if possible i then
        (.ordinary,original i.subject) ::
          (if offered i then [(.changed,tat)] else [])
      else [] := by
  have options (s : Subject) :
      Declension.blessing ⟨.benediction,String.mk (initial s),String.mk (initial s)⟩ = true ∧
      Declension.blessing ⟨.benediction,String.mk (initial s),"tātaṅ"⟩ = true := by
    rw [Declension.optionalTat.iff_spec,Declension.optionalTat.iff_spec,initial_eq]
    cases s
    · exact ⟨⟨rfl,.inl rfl,.inl rfl⟩,⟨rfl,.inl rfl,.inr rfl⟩⟩
    · exact ⟨⟨rfl,.inr rfl,.inl rfl⟩,⟨rfl,.inr rfl,.inr rfl⟩⟩
  simp only [choices,(options i.subject).1,(options i.subject).2,if_true,Bool.true_and]
  by_cases h : offered i = true
  · have c : i.citation = Technical.tatang := ((offered_iff i).mp h).2.2
    rw [c,tat_extent]
    simp only [if_pos h,initial_eq,List.cons_append,List.nil_append]
  · simp only [if_neg h,initial_eq,List.cons_append,List.nil_append]

-- connects: Panini.Certified.Technical | Panini.Certified.Declension | choices_iff | Resolve the scope of the optional replacement on the actual tu or hi of the blessing, preserving the unchanged path.
theorem choices_iff (i : Input) (p : Path) (xs : Form) :
    (p,xs) ∈ choices i ↔ Selected i p xs := by
  rw [choices_eq]
  by_cases h : possible i = true <;> by_cases k : offered i = true <;>
    simp [Selected,← possible_iff,← offered_iff,h,k]

def choose : Pass Input Path Form where
  accepts := Wish
  allows := Selected
  run := choices
  checked := choices_iff
  progress i := ⟨fun h => ⟨.ordinary,original i.subject,h,.inl ⟨rfl,rfl⟩⟩,
    fun ⟨_,_,h,_⟩ => h⟩

/-! The next pass receives the edited segment list. Only hi, tu and
tāt inhabit this handoff. Hence hi is identifiable without guessing the
grammatical status of an arbitrary homophonous ending. -/

def Recognized (xs : Form) : Prop :=
  xs = ['t','u'] ∨ xs = ['h','i'] ∨ xs = tat

def after (i : Input) (xs : Form) : StemElisions.Order :=
  {stem := .other, current := stem i,
   following := if xs == ['h','i'] then Directive.following (Directive.hi false)
                else {sounds := xs, series := .sarva},
   out := .luk}

def audible (i : Input) (xs : Form) :=
  if StemElisions.afterA (after i xs) then [] else xs

theorem luk_iff (i : Input) (xs : Form) :
    StemElisions.afterA (after i xs) = true ↔ xs = ['h','i'] := by
  rw [StemElisions.exactAfterA.iff_spec]
  have a : ∃ p, stem i = p ++ ['a'] := ⟨_,rfl⟩
  by_cases h : xs = ['h','i'] <;>
    simp [StemElisions.AfterA,after,a,h,Directive.following]

def onset : Subject → Sound
  | .bhavan => .bh
  | .tvam => .t

def voice (s : Subject) :=
  if ConsonantChoice.finalVoiced {x := .t,right := [onset s],out := .d}
    then Sound.d else .t

def dental (s : Subject) :=
  let voiced := voice s
  if ConsonantChoice.hardContact {x := voiced,right := [onset s],out := .t}
    then Sound.t else voiced

theorem dental_eq (s : Subject) :
    dental s = if s = .tvam then Sound.t else .d := by
  have voiced_eq : voice s = Sound.d := by
    have v : ConsonantChoice.finalVoiced {x := .t,right := [onset s],out := .d} = true :=
      (ConsonantChoice.exactFinalVoiced.iff_spec _).mpr
        ⟨rfl,.inr (.inr (.inr (.inl ⟨by simp,rfl⟩)))⟩
    exact if_pos v
  have hard : ConsonantChoice.hardContact
      {x := voice s,right := [onset s],out := .t} = true ↔ s = .tvam := by
    rw [voiced_eq,ConsonantChoice.exactHard.iff_spec]
    cases s <;> simp [ConsonantChoice.HardContactSpec,ConsonantChoice.Car,onset]
  unfold dental
  dsimp only
  by_cases h : s = .tvam
  · rw [if_pos (hard.mpr h),if_pos h]
  · rw [if_neg (mt hard.mp h),if_neg h,voiced_eq]

def join (i : Input) (xs : Form) :=
  stem i ++ if xs.getLast? == some 't'
      then xs.dropLast ++ [B175.code (dental i.subject)] else xs

def sound (i : Input) (xs : Form) : List (Form × Form) :=
  if xs ∈ [['t','u'],['h','i'],tat] then
    let m := audible i xs
    [(m,join i m)]
  else []

def contacted : Subject → Form
  | .bhavan => ['t','A','d']
  | .tvam => ['t','A','t']

def Finished (i : Input) (xs mid out : Form) : Prop :=
  (xs = ['t','u'] ∧ mid = ['t','u'] ∧ out = stem i ++ ['t','u']) ∨
  (xs = ['h','i'] ∧ mid = [] ∧ out = stem i) ∨
  (xs = tat ∧ mid = tat ∧ out = stem i ++ contacted i.subject)

theorem sound_tu (i : Input) :
    sound i ['t','u'] = [(['t','u'],stem i ++ ['t','u'])] := by
  simp [sound,audible,luk_iff,join]

theorem sound_hi (i : Input) :
    sound i ['h','i'] = [([],stem i)] := by
  simp [sound,audible,luk_iff,join]

theorem sound_tat (i : Input) :
    sound i tat = [(tat,stem i ++ contacted i.subject)] := by
  cases h : i.subject <;>
    simp [sound,audible,luk_iff,join,dental_eq,tat,h,contacted,B175.code]

-- connects: Panini.Certified.StemElisions | Panini.Certified.ConsonantChoice | sound_iff | The current ending governs luk and exposes the dental only on the tātaṅ branch, with rehardening before tvam.
theorem sound_iff (i : Input) (xs m w : Form) :
    (m,w) ∈ sound i xs ↔ Finished i xs m w := by
  by_cases h : Recognized xs
  · rcases h with rfl | rfl | rfl
    · rw [sound_tu]
      simp [Finished,tat]
    · rw [sound_hi]
      simp [Finished,tat]
    · rw [sound_tat]
      simp [Finished,tat]
  · simp only [Recognized,not_or] at h
    simp [sound,Finished,h.1,h.2.1,h.2.2]

def finish (i : Input) : Pass Form Form Form where
  accepts := Recognized
  allows := Finished i
  run := sound i
  checked := sound_iff i
  progress xs := by
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨_,_,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
      · exact ⟨_,_,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
    · rintro ⟨m,w,(⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- Preserve the subject and the short-a stem across the handoff.
This is a singleton input context for the two passes, permitting both
paths to carry that same context. -/
def localChoice (i : Input) : Pass Unit Path Form where
  accepts _ := choose.accepts i
  allows _ := choose.allows i
  run _ := choose.run i
  checked _ := choose.checked i
  progress _ := choose.progress i

theorem feeds (i : Input) : (localChoice i).Feeds (finish i) := by
  intro _ p x h
  change Selected i p x at h
  change Recognized x
  rcases h.2 with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases i.subject
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

def derivation (i : Input) :=
  (localChoice i).chain (finish i) (feeds i)

theorem path_exact (i : Input) (p : Path) (xs mid out : Form) :
    ((p,xs,mid),out) ∈ (derivation i).run () ↔
      Selected i p xs ∧ Finished i xs mid out :=
  (derivation i).checked () (p,xs,mid) out

def words (i : Input) := (derivation i).outputs ()

def ordinary : Subject → Form
  | .bhavan => ['t','u']
  | .tvam => []

theorem words_eq (i : Input) :
    words i = if possible i then
      (stem i ++ ordinary i.subject) ::
        (if offered i then [stem i ++ contacted i.subject] else [])
      else [] := by
  rw [words,derivation,Pass.outputs_chain]
  change ((choices i).map Prod.snd).flatMap (fun xs => (sound i xs).map Prod.snd) = _
  rw [choices_eq]
  cases possible i <;> cases offered i <;> cases s : i.subject <;>
    simp [original,ordinary,sound_tu,sound_hi,sound_tat,s]

/-- Independent endpoint criterion with no mention of the intermediate
trace, test functions, or rule numbers. -/
def Reading (i : Input) (w : Form) : Prop :=
  Wish i ∧
    ((i.subject = .bhavan ∧ (w = stem i ++ ['t','u'] ∨
      (Evidence i ∧ w = stem i ++ ['t','A','d']))) ∨
     (i.subject = .tvam ∧ (w = stem i ∨
      (Evidence i ∧ w = stem i ++ ['t','A','t']))))

-- connects: Panini.Certified.Technical | Panini.Certified.ConsonantChoice | words_exact | Pass the whole substituted ending through final voicing and contextual devoicing, ruling out a retained prefix of tu or hi.
theorem words_exact (i : Input) (w : Form) :
    w ∈ words i ↔ Reading i w := by
  rw [words_eq]
  cases h : i.subject <;> cases m : possible i <;> cases k : offered i <;>
    simp [Reading,← possible_iff,← offered_iff,h,m,k,ordinary,contacted]

theorem progress (i : Input) : Wish i ↔ ∃ w, w ∈ words i := by
  constructor
  · intro h
    exact ⟨stem i ++ ordinary i.subject, by rw [words_eq,if_pos ((possible_iff i).mpr h)]; simp⟩
  · rintro ⟨w,hw⟩
    exact ((words_exact i w).mp hw).1

/-- At most two candidates, each with a single continuation. All
recursion is inside finite list processing, with neither feedback nor a
fuel parameter. The two candidates, when present, are distinguishable. -/
theorem bounded (i : Input) : (words i).length ≤ 2 ∧ (words i).Nodup := by
  rw [words_eq]
  cases possible i <;> cases offered i <;> cases i.subject <;>
    simp [ordinary,contacted]

theorem changed_iff (i : Input) :
    stem i ++ contacted i.subject ∈ words i ↔ Wish i ∧ Evidence i := by
  rw [words_exact]
  cases h : i.subject <;> simp [Reading,h,contacted]

/-- A different marker can have exactly the same audible projection.
It cannot supply the missing tātaṅ evidence, even on a valid blessing. -/
theorem wrong_marker (i : Input) (c : Char) (hne : c ≠ 'N') :
    let j := {i with citation := bare "tAt" ++ [.marked c]}
    pronounced j.citation = pronounced Technical.tatang ∧
    stem j ++ contacted j.subject ∉ words j := by
  dsimp only
  refine ⟨rfl,?_⟩
  rw [changed_iff]
  rintro ⟨_,_,_,he⟩
  change [B004.UnitSound.said 't',.said 'A',.said 't',.marked c] = _ at he
  simp [hne] at he

def live (s : Subject) : Input :=
  ⟨"jIv".data,s,.desire,true,false,⟨[(1,.gen),(2,.gen)],[(2,3)],1⟩,Technical.tatang⟩

theorem four_readings :
    words (live .bhavan) = ["jIvatu".data,"jIvatAd".data] ∧
    words (live .tvam) = ["jIva".data,"jIvatAt".data] := by
  rw [words_eq,words_eq]
  decide

theorem controls :
    words {live .tvam with citation := bare "tAt" ++ [.marked 'k']} = ["jIva".data] ∧
    words {live .bhavan with target := ⟨[(1,.gen),(2,.gen)],[(1,3)],1⟩} = ["jIvatu".data] ∧
    words {live .bhavan with attained := true} = [] ∧
    "jIvahtAt".data ∉ words (live .tvam) ∧
    "jIvatAd".data ∉ words (live .tvam) := by
  simp only [words_eq]
  decide

end Panini.Whole.TargetChoice
