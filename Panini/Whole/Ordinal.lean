import Panini.Certified.Numerals
import Panini.Certified.StemElisions
import Panini.Certified.StemEndings
import Panini.Certified.Sandhi
import Panini.Certified.WordEndings
import Panini.Whole.Pass

/-!
# Classical ordinals from ten, selected decades and a hundred

Take an analysed numeral in a connected expression. The optional first
member gives the already joined spelling of a numeral from one through
nine and its value (digit + 1). Its addition to a decade or multiplication
of śata is part of the input analysis. We do not validate dictionary
membership, internal compound sandhi or the correspondence of this spelling
to its supplied value. Take ordinary additive readings before śata, without
subtractive expressions. Output is an unaccented IAST stem before inflection.

5.2.48–49, 56–58. The suffix is ḍaṭ. In the classical series considered
here the overt pieces after marker removal are a, m+a and tam+a. With
the consonantal augments the host is outside bha. The n of daśan then
has pada status and is lost. With bare ḍaṭ the host is bha instead.
Distinguish loss of named ti on viṃśati followed by internal a+a
pararūpa, loss of final i, and the longer technical ṭi cut. We give
6.4.142 priority over a mere i cut and use 6.4.148 for the coincident
i cut in ekaṣaṣṭa as in Bālamanoramā. We assume the marker analysis,
the stated bha/pada consequence and absence of independent changes.
Omit Vedic variants, other lexemes, period nouns, and 5.2.59–60,
which begin the distinct quotation/possession construction.

Kāśikā, Nyāsa and Bālamanoramā on the cited passages
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
-/

namespace Panini.Whole.Ordinal

open Certified
abbrev Text := List Char

inductive Member where
  | ten | twenty | thirty | sixty | seventy | hundred
  deriving DecidableEq, Repr

def value : Member → Nat
  | .ten => 10
  | .twenty => 20
  | .thirty => 30
  | .sixty => 60
  | .seventy => 70
  | .hundred => 100

def letters : Member → Text
  | .ten => ['d','a','ś','a','n']
  | .twenty => ['v','i','ṃ','ś','a','t','i']
  | .thirty => ['t','r','i','ṃ','ś','a','t']
  | .sixty => ['ṣ','a','ṣ','ṭ','i']
  | .seventy => ['s','a','p','t','a','t','i']
  | .hundred => ['ś','a','t','a']

structure Prior where
  first : Char
  rest : Text
  digit : Fin 9
  deriving DecidableEq, Repr

structure Word where
  last : Member
  prior : Option Prior := none
  deriving DecidableEq, Repr

def left (w : Word) : Text :=
  match w.prior with
  | none => []
  | some p => p.first :: p.rest

def spelling (w : Word) := left w ++ letters w.last

def count (w : Word) : Nat :=
  match w.prior with
  | none => value w.last
  | some p => if w.last = .hundred then (p.digit.val + 1) * 100
              else value w.last + (p.digit.val + 1)

structure Input where
  word : Word
  source : Batch.B063.Case := .gen
  sense : Numerals.Completion := .completesCount

def base (x : Input) : Numerals.Base :=
  {lemma := String.mk (spelling x.word), kind := .cardinal (count x.word),
   firstIsNumeral := x.word.prior.isSome, source := x.source, meaning := x.sense}

def Domain (x : Input) : Prop := x.source = .gen ∧ x.sense = .completesCount

inductive Grade where
  | bare | ma | tama
  deriving DecidableEq, Repr

def mark : Grade → Numerals.Augment
  | .bare => .none
  | .ma => .suffixStart "maṭ"
  | .tama => .suffixStart "tamaṭ"

def query (x : Input) (g : Grade) : Numerals.Ordinal :=
  ⟨base x, Numerals.datForm (base x) (mark g)⟩

/-- Non-tama options end below a hundred, with a further restriction
on the 60–99 range. Only the simplex ten here needs m. -/
def Free (w : Word) :=
  count w < 100 ∧ (count w < 60 ∨ w.prior ≠ none)

def SimpleN (w : Word) := w.last = .ten ∧ w.prior = none

def Permitted (w : Word) : Grade → Prop
  | .bare => Free w ∧ ¬ SimpleN w
  | .ma => Free w ∧ SimpleN w
  | .tama => 20 ≤ count w

def grant (x : Input) := Numerals.defaultOrdinal (query x .bare)
def nasal (x : Input) := Numerals.finalN false (query x .ma)
def addsTam (x : Input) := Numerals.tama .optional (query x .tama)
def mandatory (x : Input) :=
  Numerals.tama .hundredOrPeriod (query x .tama) ||
  Numerals.tama .sixty (query x .tama)

def choices (x : Input) : List Grade :=
  if grant x then
    (if mandatory x then [] else [if nasal x then .ma else .bare]) ++
    (if addsTam x then [.tama] else [])
  else []

private theorem grant_iff (x : Input) : grant x ↔ Domain x := by
  rw [grant, Numerals.exactCompletion.iff_spec]
  simp [Numerals.defaultSpec,Numerals.counts,Numerals.ordinalContext,query,base,
    Numerals.datForm,mark,Domain]

private theorem n_iff (w : Word) :
    (∃ f, spelling w = f ++ ['n']) ↔ w.last = .ten := by
  rw [← List.getLast?_eq_some_iff]
  cases w with
  | mk t p => cases t <;> simp [spelling,letters,List.getLast?_append]

private theorem nasal_iff (x : Input) : nasal x ↔ Domain x ∧ SimpleN x.word := by
  rw [nasal, Numerals.exactMa.iff_spec]
  simp [Numerals.maSpec,Numerals.nContext,Numerals.counts,Numerals.ordinalContext,query,
    base,Numerals.datForm,mark,Domain,SimpleN,n_iff,and_comm]

private theorem tam_iff (x : Input) : addsTam x ↔ Domain x ∧ 20 ≤ count x.word := by
  rw [addsTam,Numerals.exactOptional.iff_spec]
  simp [Numerals.optionalSpec,Numerals.ordinalContext,query,base,Numerals.datForm,mark,Domain]

private theorem not_period (w : Word) :
    String.mk (spelling w) ≠ "māsa" ∧ String.mk (spelling w) ≠ "ardhamāsa" ∧
    String.mk (spelling w) ≠ "saṃvatsara" := by
  have h : (spelling w).reverse.take 2 ≠ ['a','s'] ∧
      (spelling w).reverse.take 2 ≠ ['a','r'] := by
    cases w with
    | mk t p => cases t <;> simp [spelling,letters]
  refine ⟨fun e => h.1 ?_,fun e => h.1 ?_,fun e => h.2 ?_⟩
  all_goals exact congrArg (fun s : String => s.toList.reverse.take 2) e

private theorem free_iff (x : Input) (hx : Domain x) :
    mandatory x = false ↔ Free x.word := by
  obtain ⟨h₁,h₂,h₃⟩ := not_period x.word
  rw [← Bool.not_eq_true,mandatory,Bool.or_eq_true,Numerals.exactPeriod.iff_spec,
    Numerals.exactSixty.iff_spec]
  simp [Numerals.periodSpec,Numerals.sixtySpec,query,Numerals.datForm,mark,
    show Numerals.ordinalContext (base x) from hx,base,h₁,h₂,h₃,Free,
    Numerals.ordinalContext,hx.1,hx.2]
  by_cases h : x.word.prior = none <;> simp [h] <;> omega

theorem choices_iff (x : Input) (g : Grade) :
    g ∈ choices x ↔ Domain x ∧ Permitted x.word g := by
  by_cases hx : Domain x
  · have hf := free_iff x hx
    cases g <;> simp [choices,grant_iff,hx,nasal_iff,tam_iff,Permitted,
      List.mem_ite_nil_left,List.mem_ite_nil_right,hf] <;>
      split <;> simp_all [nasal_iff]
  · simp [choices,grant_iff,hx]

theorem productive (w : Word) : ∃ g, Permitted w g := by
  by_cases h : 20 ≤ count w
  · exact ⟨.tama,h⟩
  have hfree : Free w := ⟨by omega,Or.inl (by omega)⟩
  by_cases hn : SimpleN w
  · exact ⟨.ma,hfree,hn⟩
  · exact ⟨.bare,hfree,hn⟩

/-- The same lexical analysis supplies both the suffix tests and the
material edited after suffix selection. -/
structure Joint where
  word : Word
  grade : Grade
  deriving DecidableEq, Repr

def selection : Pass Input Numerals.Formation Joint where
  accepts := Domain
  allows x f j := Domain x ∧ j.word = x.word ∧ Permitted x.word j.grade ∧
    f = (query x j.grade).output
  run x := (choices x).map fun g => ((query x g).output, ⟨x.word,g⟩)
  checked := by
    rintro x f ⟨w,g⟩
    simp [choices_iff,eq_comm,and_assoc,and_left_comm,and_comm]
  progress := by
    intro x
    obtain ⟨g,hg⟩ := productive x.word
    exact ⟨fun h => ⟨_,⟨x.word,g⟩,h,rfl,hg,rfl⟩,fun ⟨_,_,h,_,_,_⟩ => h⟩

inductive Edit where
  | finalN | technicalTi | syllableTi | finalI | retain
  deriving DecidableEq, Repr

/-- Surface criterion for a full stem. The named ti deletion consumes
ti, then a+a gives a. Thus the combined operation replaces ati by a. -/
def loss (w : Word) : Edit → Text
  | .finalN => ['n']
  | .technicalTi => if w.last = .ten then ['a','n'] else ['a','t']
  | .syllableTi => ['a','t','i']
  | .finalI => ['i']
  | .retain => []

def audible : Grade → Text
  | .bare => ['a']
  | .ma => ['m','a']
  | .tama => ['t','a','m','a']

def Site (j : Joint) : Edit → Prop
  | .finalN => j.grade = .ma ∧ SimpleN j.word
  | .technicalTi => j.grade = .bare ∧ (j.word.last = .ten ∨ j.word.last = .thirty)
  | .syllableTi => j.grade = .bare ∧ j.word.last = .twenty
  | .finalI => j.grade = .bare ∧ (j.word.last = .sixty ∨ j.word.last = .seventy)
  | .retain => j.grade = .tama

def Result (j : Joint) (e : Edit) (s : Text) : Prop :=
  Site j e ∧ ∃ front, spelling j.word = front ++ loss j.word e ∧ s = front ++ audible j.grade

/-- Local conversion to SLP1 for the cuts. The arbitrary leading
material is an unchanged flank. The search for ṭi never enters it. -/
def slp : Char → Char
  | 'ā' => 'A'
  | 'ī' => 'I'
  | 'ū' => 'U'
  | 'ṃ' => 'M'
  | 'ṣ' => 'z'
  | 'ś' => 'S'
  | 'ṭ' => 'w'
  | c => c

def shorten (s : Text) (n : Nat) := (s.reverse.drop n).reverse

def proposal (w : Word) (k : Nat) : StemElisions.Bha :=
  {prior := (left w).map slp, body := (letters w.last).map slp,
   part := if w.last = .twenty then .vimsati else .other, bha := true,
   following := {sounds := audible .bare, marks := ['q','w']}, taddhita := true,
   out := (shorten (spelling w) k).map slp}

def named (w : Word) := StemElisions.twenty (proposal w 2)

def technical (w : Word) := StemElisions.tiDrop (proposal w 2)

/-- 6.1.97 checks the vowel actually exposed by the two-sound loss. -/
def fused (w : Word) : Bool :=
  match (proposal w 2).out.getLast? with
  | some 'a' => Sandhi.internal
      {w := ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.basic .a]⟩}
  | _ => false

def oneVowel (w : Word) :=
  let t := proposal w 1
  StemEndings.elideAI
    ⟨t.bha,(t.prior ++ t.body).dropLast,(t.prior ++ t.body).getLast?.getD ' ',
     {exposed := t.following.sounds,taddhita := t.taddhita},t.out⟩

/-- The only reachable m host here is daśan. Pass the entire stem
before and after deletion as phone lists. -/
def tenPhone : Char → Batch.B126.Phone
  | 'd' => .p .d
  | 'ś' => .p .«ś»
  | 'n' => .p .n
  | _ => .p .a

def losesN (w : Word) :=
  w.last == .ten && w.prior.isNone &&
    WordEndings.dropN
      {front := (spelling w).dropLast.map tenPhone,
       last := tenPhone ((spelling w).getLast?.getD ' '),
       out := (shorten (spelling w) 1).map tenPhone}

def selectEdit (j : Joint) : Option Edit :=
  match j.grade with
  | .tama => some .retain
  | .ma => if losesN j.word then some .finalN else none
  | .bare =>
    if j.word.last = .hundred then none
    else if named j.word then
      if fused j.word then some .syllableTi else none
    else if oneVowel j.word then some .finalI
    else if technical j.word then some .technicalTi
    else none

private theorem named_iff (w : Word) : named w ↔ w.last = .twenty := by
  rw [named, StemElisions.exactTwenty.iff_spec]
  constructor
  · intro h
    by_cases hn : w.last = .twenty
    · exact hn
    · have impossible := h.2.1
      simp [proposal,hn] at impossible
  · intro h
    refine ⟨rfl,by simp [proposal,h],by simp [proposal],
      ['v','i','M','S','a'],by simp [proposal,h,letters] <;> decide,?_⟩
    simp [proposal,spelling,h,letters,shorten] <;> decide

private theorem merge_ok (w : Word) (h : w.last = .twenty) : fused w := by
  have e : (proposal w 2).out.getLast? = some 'a' := by
    simp [proposal,spelling,h,letters,shorten,List.getLast?_append] <;> decide
  simp only [fused,e]
  apply (Sandhi.exactInternal.iff_spec _).mpr
  exact ⟨rfl,rfl,rfl,Or.inl rfl,rfl⟩

private theorem single_iff (w : Word) :
    oneVowel w ↔ w.last = .twenty ∨ w.last = .sixty ∨ w.last = .seventy ∨
      w.last = .hundred := by
  unfold oneVowel
  rw [StemEndings.exactAI.iff_spec]
  cases h : w.last <;>
    simp [proposal,spelling,h,letters,shorten,List.getLast?_append,
      List.dropLast_append_of_ne_nil] <;> decide

private theorem longer_ok (w : Word) (h : w.last = .ten ∨ w.last = .thirty) :
    technical w := by
  rw [technical,StemElisions.exactTiDrop.iff_spec]
  refine ⟨by simp [proposal],?_⟩
  rcases h with h|h
  · refine ⟨'a',['n'],?_,by decide,by decide⟩
    simp [proposal,spelling,h,letters,shorten] <;> decide
  · refine ⟨'a',['t'],?_,by decide,by decide⟩
    simp [proposal,spelling,h,letters,shorten] <;> decide

private theorem n_loss_iff (w : Word) : losesN w ↔ SimpleN w := by
  rw [losesN,Bool.and_eq_true,Bool.and_eq_true,WordEndings.exactDropN.iff_spec]
  constructor
  · exact fun h => ⟨beq_iff_eq.mp h.1.1,Option.isNone_iff_eq_none.mp h.1.2⟩
  · rcases w with ⟨t,p⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

-- connects: Panini.Certified.StemElisions | Panini.Certified.StemEndings | edit_iff | Select the full ti deletion and subsequent fusion ahead of the one-vowel loss, retaining the technical ṭi cut elsewhere on the same numeral.
theorem edit_iff (j : Joint) (e : Edit) : selectEdit j = some e ↔ Site j e := by
  rcases j with ⟨w,g⟩
  cases g with
  | tama => cases e <;> simp [selectEdit,Site]
  | ma =>
    cases e <;> by_cases h : SimpleN w <;> simp [selectEdit,Site,n_loss_iff,h]
  | bare =>
    have hm := merge_ok w
    have ht := longer_ok w
    cases h : w.last <;> simp [h] at hm ht <;>
      cases e <;> simp [selectEdit,Site,named_iff,single_iff,h,hm,ht]

def realize (j : Joint) (e : Edit) :=
  shorten (spelling j.word) (loss j.word e).length ++ audible j.grade

private theorem segment {j : Joint} {e : Edit} (h : Site j e) :
    ∃ p, spelling j.word = p ++ loss j.word e := by
  cases e with
  | retain => exact ⟨spelling j.word,by simp [loss]⟩
  | finalN =>
    exact ⟨left j.word ++ ['d','a','ś','a'],by simp [spelling,h.2.1,letters,loss]⟩
  | syllableTi =>
    exact ⟨left j.word ++ ['v','i','ṃ','ś'],by simp [spelling,h.2,letters,loss]⟩
  | technicalTi =>
    rcases h.2 with ht|ht
    · exact ⟨left j.word ++ ['d','a','ś'],by simp [spelling,ht,letters,loss]⟩
    · exact ⟨left j.word ++ ['t','r','i','ṃ','ś'],by simp [spelling,ht,letters,loss]⟩
  | finalI =>
    rcases h.2 with ht|ht
    · exact ⟨left j.word ++ ['ṣ','a','ṣ','ṭ'],by simp [spelling,ht,letters,loss]⟩
    · exact ⟨left j.word ++ ['s','a','p','t','a','t'],by simp [spelling,ht,letters,loss]⟩

private theorem remove_end (p t : Text) : shorten (p ++ t) t.length = p := by
  simp [shorten]

private theorem spelling_iff (j : Joint) (e : Edit) (s : Text) :
    selectEdit j = some e ∧ realize j e = s ↔ Result j e s := by
  rw [edit_iff,Result]
  refine and_congr_right fun h => ?_
  obtain ⟨p,hp⟩ := segment h
  rw [realize,hp,remove_end]
  constructor
  · intro hs
    exact ⟨p,rfl,hs.symm⟩
  · rintro ⟨q,hq,rfl⟩
    rw [List.append_cancel_right hq]

def Usable (j : Joint) : Prop :=
  match j.grade with
  | .ma => SimpleN j.word
  | .bare => j.word.last ≠ .hundred
  | .tama => True

private theorem usable_iff (j : Joint) : Usable j ↔ ∃ e, Site j e := by
  rcases j with ⟨w,g⟩
  constructor
  · cases g with
    | ma => exact fun h => ⟨.finalN,rfl,h⟩
    | tama => exact fun _ => ⟨.retain,rfl⟩
    | bare =>
      intro h
      change w.last ≠ .hundred at h
      cases he : w.last with
      | ten => exact ⟨.technicalTi,rfl,Or.inl he⟩
      | thirty => exact ⟨.technicalTi,rfl,Or.inr he⟩
      | twenty => exact ⟨.syllableTi,rfl,he⟩
      | sixty => exact ⟨.finalI,rfl,Or.inl he⟩
      | seventy => exact ⟨.finalI,rfl,Or.inr he⟩
      | hundred => exact (h he).elim
  · rintro ⟨e,h⟩
    cases g with
    | ma =>
      cases e <;> simp [Site] at h
      exact h
    | tama => trivial
    | bare =>
      intro hh
      change w.last = .hundred at hh
      cases e <;> simp [Site,hh] at h

def endings : Pass Joint Edit Text where
  accepts := Usable
  allows := Result
  run j := (selectEdit j).toList.map fun e => (e,realize j e)
  checked := by
    intro j e s
    simp [← spelling_iff]
    exact ⟨fun ⟨_,h,rfl,q⟩ => ⟨h,q⟩,fun ⟨h,q⟩ => ⟨e,h,rfl,q⟩⟩
  progress := by
    intro j
    rw [usable_iff]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨e,_,(spelling_iff j e _).mp ⟨(edit_iff j e).mpr h,rfl⟩⟩
    · rintro ⟨e,s,h⟩
      exact ⟨e,h.1⟩

theorem feeds : selection.Feeds endings := by
  rintro x _ ⟨w,g⟩ ⟨_,rfl,h,_⟩
  change Permitted _ g at h
  change Usable ⟨_,g⟩
  cases g with
  | ma => exact h.2
  | tama => trivial
  | bare =>
    have low := h.1.1
    intro he
    change x.word.last = .hundred at he
    cases h₀ : x.word.prior <;> simp [count,he,h₀,value] at low <;> omega

def machine := selection.chain endings feeds

def Stem (x : Input) (s : Text) :=
  Domain x ∧ ∃ g e, Permitted x.word g ∧ Result ⟨x.word,g⟩ e s

-- connects: Panini.Certified.Numerals | Panini.Certified.StemElisions | path_iff | Grade selection on the analysed numeral controls the subsequent bare, m or tam boundary and the licensed cut, retaining the marked formation in the trace.
theorem path_iff (x : Input) (f : Numerals.Formation) (j : Joint) (e : Edit) (s : Text) :
    ((f,j,e),s) ∈ machine.run x ↔
      (Domain x ∧ j.word = x.word ∧ Permitted x.word j.grade ∧
       f = (query x j.grade).output) ∧ Result j e s :=
  machine.checked x (f,j,e) s

-- connects: Panini.Certified.Numerals | Panini.Certified.WordEndings | stems_iff | Characterize the complete stem language, distinguishing the n loss of simple daśan with m from technical ṭi loss of numeral-first daśan.
theorem stems_iff (x : Input) (s : Text) : s ∈ machine.outputs x ↔ Stem x s := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨w,g⟩,e⟩,⟨hx,rfl,hg,_⟩,he⟩
    exact ⟨hx,g,e,hg,he⟩
  · rintro ⟨hx,g,e,hg,he⟩
    exact ⟨((query x g).output,⟨x.word,g⟩,e),⟨hx,rfl,hg,rfl⟩,he⟩

theorem progress (x : Input) : machine.run x ≠ [] ↔ Domain x :=
  (machine.productive x).symm

theorem continues (x : Input) (f : Numerals.Formation) (j : Joint)
    (h : (f,j) ∈ selection.run x) : ∃ e s, ((f,j,e),s) ∈ machine.run x :=
  selection.continues endings feeds h

/-! Termination and multiplicity. Two acyclic passes, no recursive
rewriting or fuel. Every licensed grade yields exactly one stem. The
second summand in choices can only add a distinctly longer form. -/

private def form (w : Word) (g : Grade) :=
  let j := Joint.mk w g
  realize j ((selectEdit j).getD .retain)

private theorem singleton (x : Input) (g : Grade) (h : g ∈ choices x) :
    endings.outputs ⟨x.word,g⟩ = [form x.word g] := by
  obtain ⟨hx,hg⟩ := (choices_iff x g).mp h
  have h₁ : selection.allows x (query x g).output ⟨x.word,g⟩ := ⟨hx,rfl,hg,rfl⟩
  obtain ⟨e,he⟩ := (usable_iff _).mp (feeds _ _ _ h₁)
  have test := (edit_iff _ _).mpr he
  simp [Pass.outputs,endings,test,form]

private theorem forms (x : Input) : machine.outputs x = (choices x).map (form x.word) := by
  rw [machine,Pass.outputs_chain]
  change (((choices x).map fun g => ((query x g).output,Joint.mk x.word g)).map
    Prod.snd).flatMap endings.outputs = _
  simp only [List.map_map,Function.comp_def,List.flatMap_map]
  suffices ∀ gs : List Grade, (∀ g ∈ gs, g ∈ choices x) →
      (gs.flatMap fun g => endings.outputs ⟨x.word,g⟩) = gs.map (form x.word) from
    this _ fun _ h => h
  intro gs
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro h
    have hg := singleton x g (h _ (by simp))
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [hg,ht]

private theorem longer (w : Word) (g : Grade) (h : g ≠ .tama) :
    form w g ≠ form w .tama := by
  have big : (form w .tama).length = (spelling w).length + 4 := by
    simp [form,selectEdit,realize,loss,audible,shorten]
  have small : (form w g).length ≤ (spelling w).length + 2 := by
    cases g <;> simp [form,realize,shorten,audible] at * <;> omega
  intro he
  rw [he,big] at small
  omega

theorem distinct (x : Input) : (machine.outputs x).Nodup := by
  rw [forms,choices]
  have h := longer x.word (if nasal x then .ma else .bare) (by split <;> decide)
  split
  · cases hm : mandatory x <;> cases ht : addsTam x <;> simp [h]
  · simp

theorem bounded (x : Input) : (machine.run x).length ≤ 2 := by
  have h : (machine.outputs x).length ≤ 2 := by
    rw [forms,List.length_map,choices]
    split
    · cases hm : mandatory x <;> cases ht : addsTam x <;> simp
    · simp
  simpa [Pass.outputs] using h

theorem two_iff (x : Input) : (machine.outputs x).length = 2 ↔
    Domain x ∧ 20 ≤ count x.word ∧ count x.word < 100 ∧
      (count x.word < 60 ∨ x.word.prior ≠ none) := by
  rw [forms,List.length_map,choices]
  by_cases hx : Domain x
  · have hf := free_iff x hx
    have ht := tam_iff x
    cases hm : mandatory x <;> cases ha : addsTam x <;>
      simp [hm,ha,hx,grant_iff,Free] at hf ht ⊢ <;> simp_all <;> omega
  · simp [hx,grant_iff]

/-- The shorter deletion is itself a valid local proposal on viṃśati.
It cannot be the edit of a surviving trace, even on a compound. -/
theorem competition (x : Input) (h : x.word.last = .twenty)
    (f : Numerals.Formation) (j : Joint) (s : Text) :
    oneVowel x.word = true ∧ ((f,j,.finalI),s) ∉ machine.run x := by
  refine ⟨(single_iff _).mpr (Or.inl h),fun hrun => ?_⟩
  obtain ⟨⟨_,hw,_,_⟩,he,_⟩ := (path_iff _ _ _ _ _).mp hrun
  simp [Site,hw,h] at he

/-! Examples include full-stem tests on competing analyses. -/

private def eka : Prior := ⟨'e',['k','a'],0⟩
private def ekaLong : Prior := ⟨'e',['k','ā'],0⟩
private def dvi : Prior := ⟨'d',['v','i'],1⟩

def read (x : Input) := (machine.outputs x).map String.mk

theorem ten_contrast :
    read {word := {last := .ten}} = ["daśama"] ∧
    read {word := ⟨.ten,some ekaLong⟩} = ["ekādaśa"] ∧
    "ekādaśama" ∉ read {word := ⟨.ten,some ekaLong⟩} := by decide

theorem full_ti :
    read {word := {last := .twenty}} = ["viṃśa","viṃśatitama"] ∧
    read {word := ⟨.twenty,some eka⟩} = ["ekaviṃśa","ekaviṃśatitama"] ∧
    "ekaviṃśata" ∉ read {word := ⟨.twenty,some eka⟩} ∧
    read {word := {last := .thirty}} = ["triṃśa","triṃśattama"] := by decide

theorem obligatory :
    read {word := {last := .sixty}} = ["ṣaṣṭitama"] ∧
    read {word := ⟨.sixty,some eka⟩} = ["ekaṣaṣṭa","ekaṣaṣṭitama"] ∧
    read {word := ⟨.hundred,some dvi⟩} = ["dviśatatama"] ∧
    "dviśata" ∉ read {word := ⟨.hundred,some dvi⟩} := by decide

theorem context_controls :
    read {word := {last := .twenty},source := .nom} = [] ∧
    read {word := ⟨.sixty,some eka⟩,sense := .physicalFilling} = [] := by decide

end Panini.Whole.Ordinal
