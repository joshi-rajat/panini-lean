import Panini.Certified.SibilantLimits
import Panini.Certified.Pause
import Panini.Whole.KharGrammar

/-!
# From a final n to the place of the surviving consonant

We take two already segmented padas. The first is bhavān, tasmin or
praśān, with a surviving final n and oral preceding vowel. The second is
a nonempty, unaccented B126 word, represented by its first phone and the
entire remaining list. Test both sounds in the chav + am condition.
An empty result means this construction has no reading at that site.

Kāśikā on 8.3.7 supplies the exception and bhavān examples. On 8.3.8
the ṛc alternative retains n at the substitution step. Only actual ru
can license nasalization (here a combining tilde) or a separate ṃ.
The resulting ru goes through 8.3.15 and the existing hard-contact
grammar. A retained n goes straight to the place rules. Output is at
the selected 8.4.40–41 contact, assuming no other intervening edit.
No internal word changes, other ru sources, subsequent doubling or
full recitation are inferred.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

namespace Panini.Whole.EarlyRu
open Batch Certified
open B126 (Phone)
open SibilantLimits

inductive Word where | bhavan | tasmin | prashan
  deriving DecidableEq

def Word.body : Word → String
  | .bhavan => "bhavā"
  | .tasmin => "tasmi"
  | .prashan => "praśā"

def Word.vowel : Word → Phone
  | .tasmin => .p .i
  | _ => .aa

structure Input where
  left : Word
  first : Phone
  rest : List Phone
  register : Register := .ordinary
  joined : Bool := true

inductive Path where | nasal | sign | stay
  deriving DecidableEq

/-- Evidence about the two actual words. No rule number, proposed edit,
or precomputed membership flag is supplied. -/
def Eligible (i : Input) :=
  i.joined = true ∧ i.left ≠ .prashan ∧
  i.first.radical ∈ [Sound.ch,.«ṭh»,.th,.c,.«ṭ»,.t] ∧
  ∃ y ys, i.rest = y :: ys ∧ Am (.plain y)

def Licensed (i : Input) (t : Path) :=
  Eligible i ∧ (t = .stay → i.register = .rc)

def byPlace (x : Sound) (pal retro dental : Char) : Char :=
  match x with
  | .c | .ch => pal
  | .«ṭ» | .«ṭh» => retro
  | _ => dental

/-- The target spelling depends on the manner of the surviving consonant
and the place of the actual next stop. -/
def expected (i : Input) : Path → Char
  | .stay => byPlace i.first.radical 'ñ' 'ṇ' 'n'
  | _ => byPlace i.first.radical 'ś' 'ṣ' 's'

def stem (i : Input) (t : Path) :=
  i.left.body ++ (match t with | .nasal => "̃" | .sign => "ṃ" | .stay => "")

def printEdge (i : Input) (t : Path) (z : Char) :=
  stem i t ++ String.singleton z ++ Ru.spell (i.first :: i.rest)

def Reading (i : Input) (t : Path) (w : String) :=
  Licensed i t ∧ w = printEdge i t (expected i t)

def site (i : Input) (out : Substitution) : Border :=
  { register := i.register, connected := i.joined, key := i.left.body ++ "n",
    previous := .plain i.left.vowel, next := .plain i.first,
    following := i.rest.head?.map Sibilants.Letter.plain, out }

theorem conditions (i : Input) (s : Substitution) :
    AtEdge (site i s) .n ∧ BeforeChav (site i s) ↔ Eligible i := by
  have key : i.left.body ++ "n" ≠ "praśān" ↔ i.left ≠ .prashan := by
    cases i.left <;> decide
  have tail : AfterAm (site i s) ↔ ∃ y ys, i.rest = y :: ys ∧ Am (.plain y) := by
    cases h : i.rest <;> simp [AfterAm,site,h]
  rw [BeforeChav,tail]
  simp [Eligible,AtEdge,site,key,Chav,Sibilants.Among,Sibilants.base]

def replacement : Path → Substitution
  | .stay => .keep .n
  | _ => .ru

def offer (i : Input) (t : Path) :=
  let q := site i (replacement t)
  if i.register == .rc then rcChav q else dental q

theorem offer_iff (i : Input) (t : Path) : offer i t = true ↔ Licensed i t := by
  have h := conditions i (replacement t)
  by_cases r : i.register = .rc <;> cases t <;>
    simp [offer,r,exactRcChav.iff_spec,exactDental.iff_spec,RcChavSpec,DentalSpec,
      EitherN,Licensed,show ∀ s, (site i s).register = i.register from fun _ => rfl,
      show ∀ s, (site i s).out = s from fun _ => rfl,replacement] at h ⊢ <;>
      exact h

def treatment (i : Input) (t : Path) : Bool :=
  let q := site i (replacement t)
  match t with
  | .stay => true
  | .nasal => nasalChoice {border := q, out := (q.previous,true)}
  | .sign => insertSign ⟨{border := q, out := (q.previous,false)},[q.previous,.anusvara]⟩

/-- Chav excludes aṭ. In particular the ā in bhavān does not suffice
for the compulsory 8.3.3 reading. -/
theorem both (i : Input) (h : Eligible i) :
    treatment i .nasal = true ∧ treatment i .sign = true := by
  have d : DentalSpec (site i .ru) :=
    ⟨((conditions i .ru).mpr h).1,((conditions i .ru).mpr h).2,rfl⟩
  have s : SourceSpec (site i .ru) := ⟨rfl,.inr (.inr (.inl d))⟩
  have a : ¬ AtClass (.plain i.first) := by
    have u := h.2.2.1
    simp only [AtClass,Sibilants.Among,Sibilants.base,Option.some.injEq,exists_eq_left']
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with u|u|u|u|u|u <;> rw [u] <;> decide
  have f : ¬ ForceSpec (site i .ru) := fun v => a v.2
  simp [treatment,replacement,exactNasalChoice.iff_spec,exactSign.iff_spec,
    InsertSignSpec,NasalChoiceSpec,s,f]

def paths (i : Input) :=
  [Path.nasal,.sign,.stay].filter fun t => offer i t && treatment i t

theorem admitted (i : Input) (t : Path) : t ∈ paths i ↔ Licensed i t := by
  rw [paths,List.mem_filter,Bool.and_eq_true,offer_iff]
  refine ⟨fun h => h.2.1, fun h => ⟨by cases t <;> decide,h,?_⟩⟩
  obtain ⟨n,s⟩ := both i h.1
  cases t
  · exact n
  · exact s
  · rfl

def window (i : Input) : Khar.Window := ⟨i.first,i.rest.head?⟩

/-- The inherited am test also excludes the 8.3.35 blocker. -/
theorem window_shape (i : Input) (h : Eligible i) :
    (window i).cls = .ordinary ∧ (window i).cluster = false := by
  have c := h.2.2.1
  obtain ⟨y,ys,rest,a⟩ := h.2.2.2
  constructor
  · change Khar.group i.first = .ordinary
    revert c
    cases i.first with
    | p x => cases x <;> decide
    | _ => decide
  · have no : ¬ Sibilants.Shar (.plain y) := by
      simp only [Am,Sibilants.Among,Sibilants.base,Option.some.injEq,exists_eq_left'] at a
      simp only [Sibilants.Shar,Sibilants.Among,Sibilants.base,Option.some.injEq,exists_eq_left']
      intro bad
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with b|b|b <;> rw [b] at a <;> exact (by decide : ¬ _) a
    have notHiss := mt (Khar.inventory y).2.2.1.mpr no
    simp [window,Khar.Window.cluster,rest,notHiss]

def breath (i : Input) (t : Path) :=
  let b := (stem i t).data
  let last := match replacement t with
    | .ru => B191.Phone.ru
    | .keep _ => B191.na
  Pause.visargaRun ⟨b,last,Ru.atSite (some i.first),b ++ ['ḥ']⟩

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Pause | feeds_visarga | A licensed ru path preserves its nasal spelling and supplies a hard onset for the actual final r.
theorem feeds_visarga (i : Input) (t : Path) (h : t ∈ paths i) :
    breath i t = true ↔ replacement t = .ru := by
  have g := (window_shape i ((admitted i t).mp h).1).1
  have hard := (Khar.inventory i.first).1.mpr (by
    change (window i).cls ≠ .other
    rw [g]
    decide)
  have k := (Ru.breath_iff [] (some i.first)).mpr (.inr hard)
  have e := (Pause.exactVisarga.iff_spec _).mp k
  cases t <;> simp [breath,replacement,Pause.exactVisarga.iff_spec,Pause.Visarga,B191.na,e.2.1]

def nasalQuery (p : Phone) (result : Sound) : Consonants.Contact :=
  ⟨.n,p.radical,false,.pada .other,false,result⟩

def keepN (p : Phone) : Char :=
  if Consonants.runPal (nasalQuery p .«ñ») then 'ñ'
  else if Consonants.runRetro (nasalQuery p .«ṇ») then 'ṇ' else 'n'

theorem kept_place (i : Input) (h : Eligible i) : keepN i.first = expected i .stay := by
  have c := h.2.2.1
  simp only [keepN,Consonants.exactPalatal.iff_spec,Consonants.exactRetroflex.iff_spec,
    Consonants.palSpec,Consonants.retroSpec,Consonants.veto42,Consonants.veto43,
    Consonants.veto44,nasalQuery,Consonants.matchesRow,List.zip,expected]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c
  rcases c with c|c|c|c|c|c <;> rw [c] <;> decide

def finish (p : Khar.Rank) (i : Input) (t : Path) : List Char :=
  match replacement t with
  | .keep _ => [keepN i.first]
  | .ru => if breath i t then (Khar.grammar p).outputs (window i) else []

-- connects: Panini.Certified.Pause | Panini.Whole.KharGrammar | continues | Each admitted choice continues to exactly one edge sound for every ranking of the hard-contact rules.
theorem continues (p : Khar.Rank) (i : Input) (t : Path) (h : t ∈ paths i) :
    finish p i t = [expected i t] := by
  have e := ((admitted i t).mp h).1
  obtain ⟨g,k⟩ := window_shape i e
  have z : Khar.realize i.first .dental = byPlace i.first.radical 'ś' 'ṣ' 's' := by
    rw [eq_comm,Khar.letter_iff,Khar.Realized,Khar.Pal,Khar.Retro]
    have c := e.2.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with c|c|c|c|c|c <;> rw [c] <;> decide
  have v : (Khar.grammar p).outputs (window i) = [byPlace i.first.radical 'ś' 'ṣ' 's'] := by
    rw [Khar.writes,g,k,← z]
    rfl
  cases t with
  | stay => exact congrArg (fun x => [x]) (kept_place i e)
  | _ => simp [finish,replacement,(feeds_visarga i _ h).mpr rfl,v,expected]

def run (p : Khar.Rank) (i : Input) : List (Path × String) :=
  (paths i).flatMap fun t => (finish p i t).map fun z => (t,printEdge i t z)

theorem normalized (p : Khar.Rank) (i : Input) :
    run p i = (paths i).map fun t => (t,printEdge i t (expected i t)) := by
  unfold run
  generalize hx : paths i = xs
  have sub : xs ⊆ paths i := hx ▸ List.Subset.refl _
  clear hx
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have h := sub (List.mem_cons_self (a := t) (l := ts))
    simp only [List.flatMap_cons,continues p i t h,List.map_nil,List.cons_append,
      List.nil_append,List.map_cons,ih (fun _ m => sub (List.mem_cons_of_mem _ m))]

-- connects: Panini.Certified.SibilantLimits | Panini.Whole.KharGrammar | sound_complete | Final n enters the hard-contact grammar only through actual ru, with distinct verse retention and two nasal treatments.
theorem sound_complete (p : Khar.Rank) (i : Input) (t : Path) (w : String) :
    (t,w) ∈ run p i ↔ Reading i t w := by
  simp only [normalized,List.mem_map,admitted,Reading,Prod.mk.injEq]
  exact ⟨fun ⟨_,h,rfl,k⟩ => ⟨h,k.symm⟩,fun ⟨h,k⟩ => ⟨t,h,rfl,k.symm⟩⟩

theorem progress (i : Input) : Eligible i ↔ ∃ t w, Reading i t w := by
  exact ⟨fun h => ⟨.nasal,_,⟨h,by simp⟩,rfl⟩,fun ⟨_,_,h,_⟩ => h.1⟩

def grammar (p : Khar.Rank) : Pass Input Path String where
  accepts := Eligible
  allows := Reading
  run := run p
  checked := sound_complete p
  progress := progress

/-- A fixed filter and a singleton continuation per success. The only
unbounded text operation spells the finite, unchanged right word. -/
theorem bounded (p : Khar.Rank) (i : Input) : (run p i).length ≤ 3 := by
  rw [normalized,List.length_map]
  exact List.length_filter_le _ _

theorem witness (p : Khar.Rank) (i : Input) (h : Eligible i) :
    (Path.sign,printEdge i .sign (expected i .sign)) ∈ run p i :=
  (sound_complete ..).mpr ⟨⟨h,by simp⟩,rfl⟩

def tarati : Input :=
  {left := .bhavan,first := .p .t,rest := [.p .a,.p .r,.p .a,.p .t,.p .i]}

def tva : Input :=
  {left := .tasmin,first := .p .t,rest := [.p .v,.aa],register := .rc}

theorem readings :
    (grammar Khar.tie).outputs tarati = ["bhavā̃starati","bhavāṃstarati"] ∧
    (grammar Khar.tie).outputs tva = ["tasmĩstvā","tasmiṃstvā","tasmintvā"] ∧
    (grammar Khar.tie).outputs {tva with register := .yajus} =
      ["tasmĩstvā","tasmiṃstvā"] := by decide

theorem places :
    (grammar Khar.tie).outputs
        {tarati with first := .p .c,rest := [.p .i,.p .n,.p .o,.p .t,.p .i]} =
      ["bhavā̃ścinoti","bhavāṃścinoti"] ∧
    (grammar Khar.tie).outputs
        {tarati with first := .p .«ṭ»,rest := [.ii,.p .k,.p .a,.p .t,.p .e]} =
      ["bhavā̃ṣṭīkate","bhavāṃṣṭīkate"] := by decide

theorem controls :
    run Khar.tie {tarati with left := .prashan} = [] ∧
    run Khar.tie {tarati with first := .p .k} = [] ∧
    run Khar.tie {tarati with rest := .p .s :: tarati.rest} = [] ∧
    run Khar.tie {tarati with joined := false} = [] ∧
    run Khar.tie {tarati with rest := []} = [] := by decide

end Panini.Whole.EarlyRu
