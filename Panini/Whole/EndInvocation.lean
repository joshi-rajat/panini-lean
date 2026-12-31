import Panini.Certified.KrtQualifications
import Panini.Certified.Bases
import Panini.Certified.VerbAlternation
import Panini.Certified.StemElisions
import Panini.Certified.StemLength
import Panini.Certified.WordEndings
import Panini.Whole.Address
import Panini.Whole.KharGrammar

/-!
# The two long vowels behind he ukthaśāḥ

Kāśikā on 3.2.71 gives uktha as object or means of śaṃs, stipulated nasal
loss, and ṇvin for the agent. The Nyāsa assigns vṛddhi to ṇ. The ḍas
supplement applies at the pada. Kāśikā on 8.2.67 expressly includes
**he ukthaśāḥ** under ca. The Nyāsa describes loss of the address ending
before ḍas and ṭi loss. Thus the earlier ṇit grade disappears. Even after
restoring -as, 6.4.14 cannot supply a long vowel in sambuddhi. Ordinary
8.2.66 would give ru but leave a short. The force of the special form
is precisely the new long ā. Compare the first case outside address.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm

The graph supplies the actual addressee or a separate ordinary nominal
reading supplies its remaining demands. 2.3.46–49 determine the first case
and the singular address designation. We retain the underlying su for
pada status and for the nonvocative comparison after deletion.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.14.htm

The endpoint is the word itself at pause or its contact with a supplied
t-initial pada. Kāśikā gives vṛkṣas tarati and puruṣaḥ tsaruḥ under the
two competing prescriptions. Our t-joins are predictions, not quotations.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.35.htm

Only this one nonneuter mantra derivative and singular first case.
The lexical analysis, register, semantics, marker interpretation of ṇvin
and ḍas, and retention of the identities through ordinary lopa are given.
No other kṛt readings, accents, length of a distant call, internal changes
in the next word, further recitation variants or claim of Vedic occurrence.
The output omits the preceding particle he. Rejection is specific to this
analysis. Whole.Address previously exposed a short-a vocative, and EarlyRu
started from final n. Here neither of those endings enters the contact.
-/

namespace Panini.Whole.EndInvocation

open Batch Certified
open B063 (Count)
open B126 (Phone Form)
open KrtQualifications (Source Result mantra exactMantra)
open WordEndings (Final longInvocation exactInvocation)

inductive Intent where
  | address (acts : Address.Acts)
  | report (demands : List CaseOptions.Content)

inductive Contact where
  | pause
  | dental (afterT : Form)

structure Input where
  source : Source
  intent : Intent
  number : Count
  next : Contact

inductive Cause where | exceptional | regular
  deriving DecidableEq

def Reciter (s : Source) :=
  s.dhatu = "śaṃs" ∧ s.speech = .mantra ∧ s.preverbs = [] ∧ s.word = "uktha" ∧
    (s.link = .object ∨ s.link = .means) ∧ s.role = .agent

def Intent.Licensed : Intent → Prop
  | .address g => Genitives.Addressee g
  | .report xs => ∀ a ∈ xs, a = .stem ∨ a = .gender ∨ a = .measure ∨ a = .number

def Intent.cause : Intent → Cause
  | .address _ => .exceptional
  | .report _ => .regular

def Domain (x : Input) := Reciter x.source ∧ x.intent.Licensed ∧ x.number = .sg

/-- Restrict the source root, then use the actual generated pre-affix
combination. In particular, the lexical key śaṃs is not the later śas. -/
def roots (s : Source) : List Result :=
  if s.dhatu == "śaṃs" then mantra s else []

def grant : Result := ⟨"ṇvin","ukthaśas"⟩

theorem roots_iff (s : Source) (r : Result) :
    r ∈ roots s ↔ Reciter s ∧ r = grant := by
  have m : r ∈ mantra s ↔ KrtQualifications.Mantra ⟨s,r⟩ :=
    (KrtQualifications.permits_iff mantra ⟨s,r⟩).symm.trans (exactMantra.iff_spec _)
  by_cases e : s.dhatu = "śaṃs"
  · simp [roots,e,m,KrtQualifications.Mantra,Reciter,grant,and_assoc]
  · simp [roots,e,Reciter]

theorem one_root (s : Source) (h : Reciter s) : roots s = [grant] := by
  obtain ⟨d,m,p,w,l,a⟩ := h
  rcases l with l|l <;>
    simp [roots,mantra,KrtQualifications.make,d,m,p,w,l,a,grant] <;> rfl

def first (i : Intent) (n : Count) :=
  match i with
  | .address g => Address.calling (Address.call g n)
  | .report xs => CaseOptions.plain (Cases.canonical xs n .nom)

def called (i : Intent) (n : Count) :=
  match i with
  | .address g => Address.singular (Address.call g n)
  | .report _ => false

def selectSu (i : Intent) (n : Count) :=
  first i n && Address.strip (B063.sup .nom n)

-- connects: Panini.Certified.CaseOptions | Panini.Whole.Address | su_iff | Both grounds for the first case must yield the actual singular affix whose marker leaves s.
theorem su_iff (i : Intent) (n : Count) :
    selectSu i n = true ↔ i.Licensed ∧ n = .sg := by
  have e : B063.sup .nom n = B063.sup .nom .sg ↔ n = .sg := by cases n <;> decide
  cases i <;> simp [selectSu,first,Intent.Licensed,Address.admits,Address.stripped,e,
    CaseOptions.exactPlain.iff_spec,CaseOptions.plainSpec]
  intro
  rfl

theorem motive (i : Intent) (n : Count) (h : selectSu i n = true) :
    called i n = true ↔ i.cause = .exceptional := by
  obtain ⟨a,rfl⟩ := (su_iff i n).mp h
  cases i with
  | address g => exact iff_of_true ((Address.single g _).mpr ⟨a,rfl⟩) rfl
  | report _ => simp [called,Intent.cause]

/-- Aligned B126, SLP1 and IAST projections of the one segmented stem.
The penult is absent from the part surviving ṭi loss. -/
def front : Form := [.p .u,.p .k,.p .th,.p .a,.p .«ś»]
def slp (xs : Form) := (Grammar.Phonemes.slp (xs.map Grammar.Phonemes.from126)).toList
def raised : Form := front ++ [.aa,.p .s]
def grade (r : Result) : VerbAlternation.Site :=
  {left := slp front,trial := 'a',right := ['s'],
   a := {cls := .ardha,text := ['v'],marks := if r.affix == "ṇvin" then [.nn] else []},
   out := slp raised}

def zeroVi (r : Result) : LexicalChanges.ViSite :=
  ⟨raised, .krt, [.p .v,.p .i], if r.affix == "ṇvin" then [.p .v] else [], raised⟩

def zeroSu (r : Result) (v : Bool) : LexicalChanges.LossSite :=
  ⟨(zeroVi r).out.dropLast, .p .s, .neither, .su, v, .p .s, [], (zeroVi r).out⟩

def site (r : Result) (v : Bool) : StemElisions.Bha :=
  {prior := [],part := .other,body := slp (zeroSu r v).out,bha := false,
   following := {sounds := ['a','s'],marks := ['q']},mantra := true,out := slp front}

def exposed (r : Result) (v : Bool) :=
  r.text == Ru.spell (front ++ [.p .a,.p .s]) &&
  VerbAlternation.penultRun (grade r) && LexicalChanges.loseVi (zeroVi r) &&
  LexicalChanges.loss68 (zeroSu r v) && StemElisions.tiDrop (site r v)

/-- The graded ā is part of ṭi. The vowel now visible in -as belongs
to the new suffix, even when its form matches earlier material. -/
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.StemElisions | renewal | The ṇit grade disappears with ṭi when the exposed pada takes ḍas.
theorem renewal {s : Source} {r : Result} (h : r ∈ roots s) (v : Bool) :
    exposed r v = true ∧ (site r v).body = "ukTaSAs".toList ∧
      (site r v).out ++ (site r v).following.sounds = "ukTaSas".toList := by
  obtain ⟨_,rfl⟩ := (roots_iff s r).mp h
  refine ⟨?_,rfl,rfl⟩
  simp only [exposed,Bool.and_eq_true,VerbAlternation.exactPenult.iff_spec,
    LexicalChanges.exactVi.iff_spec,LexicalChanges.exactEnding.iff_spec,
    StemElisions.exactTiDrop.iff_spec]
  refine ⟨⟨⟨⟨rfl,⟨.inr (by decide),rfl,'s',rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
    ⟨.inl ⟨rfl,.inl rfl⟩,rfl,rfl,rfl⟩⟩,?_⟩
  exact ⟨by simp [site], 'A',['s'], rfl, by decide, by simp [StemElisions.vowels]⟩

def pada (x : Input) (r : Result) :=
  selectSu x.intent x.number && Bases.word [.material r.text,.affix (.sup 0)]

def ordinary (r : Result) (v : Bool) : StemLength.Nominal × StemLength.Origin :=
  let a := site r v
  (⟨⟨a.out,'a',a.following.sounds.tail,a.out ++ ['A','s']⟩,
    if v then .sambuddhi else .su,true⟩,.other)

theorem regular_iff (r : Result) (v : Bool) :
    StemLength.asRun (ordinary r v) = true ↔ v = false := by
  rw [StemLength.exactAtuAs.iff_spec]
  cases v <;> simp [ordinary,StemLength.AtuAs,site]

abbrev Edge := String × Final

def prepared (r : Result) (v : Bool) :=
  (Grammar.Phonemes.slpToIAST? (String.mk (site r v).out)).getD ""

def special (x : Input) (r : Result) (v : Bool) : WordEndings.Mantra :=
  {prior := x.source.word, root := String.mk (r.text.toList.drop x.source.word.length),
   ritualText := x.source.speech == .mantra, nvin := r.affix == "ṇvin",
   dasSuffix := exposed r v, vocative := v, pada := pada x r,
   out := (prepared r v ++ "ā",.ru)}

def regularBody (r : Result) (v : Bool) :=
  prepared r v ++ (if StemLength.asRun (ordinary r v) then "ā" else "a")

def fallback (x : Input) (r : Result) (v : Bool) : Pause.RuQuery :=
  let b := (regularBody r v).toList
  ⟨b,'s',pada x r,(b,.ru)⟩

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.WordEndings | special_iff | The nasal-free root from the licensed mantra combination reaches 8.2.67 exactly in address.
theorem special_iff {x : Input} {r : Result} (h : r ∈ roots x.source)
    (u : selectSu x.intent x.number = true) (v : Bool) :
    longInvocation (special x r v) = true ↔ v = true := by
  have hp : pada x r = true := by
    rw [pada,Bool.and_eq_true,Bases.exactWord.iff_spec]
    exact ⟨u,.inl ⟨[.material r.text],0,rfl⟩⟩
  have a := (renewal h v).1
  obtain ⟨⟨_,m,_,w,_⟩,rfl⟩ := (roots_iff _ _).mp h
  rw [exactInvocation.iff_spec,WordEndings.LongInvocationSpec]
  refine ⟨fun b => b.2.2.2.1,fun b => ?_⟩
  refine ⟨?_,rfl,a,b,hp,.inr (.inr (.inr ⟨w,?_,rfl⟩))⟩
  · simp [special,m]
  · simp only [special,w]
    rfl

def route (x : Input) (r : Result) : List (Cause × Edge) :=
  let v := called x.intent x.number
  let q := special x r v
  if exposed r v && pada x r then
    if longInvocation q then [(.exceptional,q.out)]
    else if Pause.ruRun (fallback x r v) then
      [(.regular,regularBody r v,.ru)] else []
  else []

def longEdge : Edge := ("ukthaśā",.ru)

-- connects: Panini.Certified.WordEndings | Panini.Certified.Pause | priority | Ordinary ru is independently possible even in address. Its short body must then be displaced.
theorem priority {x : Input} {r : Result} (h : r ∈ roots x.source)
    (u : selectSu x.intent x.number = true) :
    let v := called x.intent x.number
    Pause.ruRun (fallback x r v) = true ∧
      regularBody r v = (if v then "ukthaśa" else "ukthaśā") ∧
      route x r = [(x.intent.cause,longEdge)] := by
  let v := called x.intent x.number
  have p : pada x r = true := by simp only [pada,u,Bool.true_and]; rfl
  have o : Pause.ruRun (fallback x r v) = true := by
    rw [Pause.exactRu.iff_spec]
    exact ⟨p,.inl rfl,rfl,rfl⟩
  have b : regularBody r v = (if v then "ukthaśa" else "ukthaśā") := by
    simp only [regularBody,regular_iff]
    cases v <;> rfl
  refine ⟨o,b,?_⟩
  unfold route
  change (if exposed r v && pada x r then _ else _) = _
  rw [(renewal h v).1,p]
  have s := special_iff h u v
  have m : v = true ↔ x.intent.cause = .exceptional := motive _ _ u
  have y : (special x r v).out = longEdge := rfl
  simp only [Bool.true_and,if_true]
  by_cases e : v = true
  · rw [if_pos (s.mpr e),y,m.mp e]
  · have c : x.intent.cause = .regular := by
      have k := mt m.mpr e
      cases j : x.intent.cause with
      | exceptional => exact False.elim (k j)
      | regular => rfl
    rw [if_neg (mt s.mp e),if_pos o,b,if_neg e,c]
    rfl

/-- Right words are segmented. The onset t is fixed, but the next
phone, including the presence of any sibilant, is read from the word. -/
def Contact.site : Contact → B191.Site
  | .pause => .pause
  | .dental _ => .across (.unvoiced .dental false)

def mark (e : Edge) : B191.Phone :=
  match e.2 with
  | .ru => .ru
  | .plain _ => .s

def join (j : Contact) (e : Edge) : List String :=
  if Pause.visargaRun ⟨e.1.toList,mark e,j.site,e.1.toList ++ ['ḥ']⟩ then
    match j with
    | .pause => [e.1 ++ "ḥ"]
    | .dental xs =>
      ((Khar.grammar Khar.tie).outputs ⟨.p .t,xs.head?⟩).map fun z =>
        e.1 ++ String.singleton z ++ Ru.spell (.p .t :: xs)
  else []

def sibilant (xs : Form) :=
  xs.head?.any (fun p => [Sound.«ś»,.«ṣ»,.s].contains p.radical)

def surface : Contact → String
  | .pause => "ukthaśāḥ"
  | .dental xs =>
    (if sibilant xs then "ukthaśāḥ" else "ukthaśās") ++ Ru.spell (.p .t :: xs)

-- connects: Panini.Certified.Pause | Panini.Whole.KharGrammar | contact_result | From actual tagged ru obtain visarga, then protect it precisely before t plus a sibilant.
theorem contact_result (j : Contact) : join j longEdge = [surface j] := by
  have h : Pause.visargaRun ⟨longEdge.1.toList,mark longEdge,j.site,
      longEdge.1.toList ++ ['ḥ']⟩ = true := by
    rw [Pause.exactVisarga.iff_spec]
    refine ⟨.inr rfl,?_,rfl⟩
    cases j with
    | pause => exact .inl rfl
    | dental _ => exact .inr (.inl ⟨_,rfl,.inl ⟨.dental,false,rfl⟩⟩)
  unfold join
  rw [if_pos h]
  cases j with
  | pause => rfl
  | dental xs =>
    have c : (Khar.Window.mk (.p .t) xs.head?).cluster = sibilant xs := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases y with
        | p z => cases z <;> rfl
        | _ => rfl
    simp only [Khar.writes,c,surface]
    cases sibilant xs <;> rfl

abbrev History := Result × Cause × Edge

def run (x : Input) : List (History × String) :=
  (roots x.source).flatMap fun r =>
    (route x r).flatMap fun t =>
      (join x.next t.2).map fun w => ((r,t),w)

def correct (x : Input) : History × String :=
  ((grant,x.intent.cause,longEdge),surface x.next)

theorem normalized (x : Input) :
    (Domain x → run x = [correct x]) ∧ (¬Domain x → run x = []) := by
  constructor
  · rintro ⟨s,u⟩
    have m : grant ∈ roots x.source := (roots_iff _ _).mpr ⟨s,rfl⟩
    have f := (priority m ((su_iff _ _).mpr u)).2.2
    simp [run,one_root _ s,f,contact_result,correct]
  · intro k
    by_cases s : Reciter x.source
    · have a : selectSu x.intent x.number ≠ true := fun u => k ⟨s,(su_iff _ _).mp u⟩
      simp [run,one_root _ s,route,pada,a]
    · have e : roots x.source = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun r m => s ((roots_iff _ _).mp m).1
      simp [run,e]

def Reading (x : Input) (t : History) (w : String) :=
  Domain x ∧ t = (grant,x.intent.cause,longEdge) ∧ w = surface x.next

-- connects: Panini.Whole.Address | Panini.Whole.KharGrammar | sound_complete | The singular use fixes the cause of the same long form before the actual following word decides the final consonant.
theorem sound_complete (x : Input) (t : History) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  by_cases a : Domain x
  · simp [(normalized x).1 a,Reading,correct,a]
  · simp [(normalized x).2 a,Reading,a]

def grammar : Pass Input History String where
  accepts := Domain
  allows := Reading
  run := run
  checked := sound_complete
  progress _ := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem progress (x : Input) : run x ≠ [] ↔ Domain x := (grammar.productive x).symm

/-- Fixed passes over finite lists with no recursive rule re-entry. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  by_cases h : Domain x
  · simp [(normalized x).1 h]
  · simp [(normalized x).2 h]

theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ w = surface x.next := by
  rw [Pass.realizes]
  change (∃ t, Reading x t w) ↔ _
  exact ⟨fun ⟨_,a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨_,a,rfl,b⟩⟩

def exampleCall : Input :=
  ⟨{dhatu := "śaṃs",word := "uktha",speech := .mantra},
    .address ⟨2,[(.call,2)]⟩,.sg,.pause⟩

def report : Input := {exampleCall with intent := .report [.stem,.gender,.number]}

theorem histories :
    run exampleCall = [((grant,.exceptional,longEdge),"ukthaśāḥ")] ∧
    run report = [((grant,.regular,longEdge),"ukthaśāḥ")] ∧
    grammar.outputs {exampleCall with source.link := .means} = ["ukthaśāḥ"] := by
  decide

/-- Predicted contacts with tara and tsaru, leaving any further
inflection and changes inside the right member outside this test. -/
theorem predictions :
    grammar.outputs {exampleCall with next := .dental [.p .a,.p .r,.p .a]} =
      ["ukthaśāstara"] ∧
    grammar.outputs {exampleCall with next := .dental [.p .s,.p .a,.p .r,.p .u]} =
      ["ukthaśāḥtsaru"] := by decide

theorem controls :
    "ukthaśaḥ" ∉ grammar.outputs exampleCall ∧
    run {exampleCall with source.speech := .otherVedic} = [] ∧
    run {exampleCall with source.link := .agent} = [] ∧
    run {exampleCall with source.dhatu := "śas"} = [] ∧
    run {exampleCall with intent := .address ⟨2,[(.call,1)]⟩} = [] ∧
    run {exampleCall with number := .du} = [] ∧
    run {report with intent := .report [.stem,.connection]} = [] :=
  ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.EndInvocation
