import Panini.Derivation.VerbalStem
import Panini.Batch.B123
import Panini.Batch.B160
import Panini.Batch.B194
import Panini.Batch.B197
import Panini.Grammar.Phonemes

/-!
# At the imperative boundary, 3.4.85–93

Ordinary agent commands on kṛ (tanādi), lū and pū (kryādi), and
reduplicated yu 'ward off'. A request supplies the intended pada
where available. We take both series for the first three and the
regular parasmaipada series for yu. We include the Vedic contrast
specifically for second singular yu, following the example yuyodhi
in the Kāśikā at 6.4.103. The choice is whether hi retains p.
Vedic person exchanges, exceptional pada grants, alternative tāt,
accent, upasargas and external sandhi are outside this inventory.

A command records the root, person, number, pada and whether the
special p-retaining variant was used. The ordinary and Vedic
nonretaining analyses share one such record. The inverse returns
the commands in scope, without inferring a textual register from an
ordinary spelling. Internal characters use SLP1 and words use IAST.

Kāśikā on the limited laṅ analogy, i in hi and ni, the prathama
middle endings and the uttama forms of kṛ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.85.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
https://www.natarajaguru.com/sutra/?id=34088
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.93.htm
-/

namespace Panini.Derivation.ImperativeEndings

open Batch Grammar
open B018 (Person Vacana Pada)
open Personal (Agreement Material person62 number62 slot to62 spell)

def second : Agreement := ⟨.madhyama,.eka⟩

def material (reg : B062.Register) (a : Agreement) (d : Pada) : Material :=
  let e := B062.imperative reg (to62 d) (person62 a.person) (number62 a.number)
  ⟨spell e.augment,spell e.body,e.pit⟩

/-- B061 has already expanded the jh of its active plural.
Remove this difference of stage before comparing. -/
def simpleBody (e : Material) : String :=
  VerbalStem.spellEnding (VerbalStem.expanded e)

-- coverage: 3.4.85 | secondary_alignment | Compare against the separately edited laṅ endings. Agreement of bare active bodies holds in exactly five slots.
-- coverage: 3.4.86 | secondary_alignment | In the simple active comparison only the two prathama i endings become u, leaving hi and ni intact.
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | secondary_alignment | All nine simple parasmaipada termination bodies match after expanding jh. The ā augment is separate.
theorem secondary_alignment (reg : B062.Register) (a : Agreement) :
    let b := simpleBody (material reg a .parasmai)
    b = (B061.secondary true (slot a)).text ∧
    (b = (B061.secondary false (slot a)).text ↔
      a.number = .dvi ∨ (a.number = .bahu ∧ a.person ≠ .prathama)) ∧
    (b.data.getLast? = some 'u' ↔ a.person = .prathama ∧ a.number ≠ .dvi) ∧
    (b.data.getLast? = some 'i' ↔ a.number = .eka ∧ a.person ≠ .prathama) := by
  obtain ⟨p,n⟩ := a
  cases p <;> cases n <;> exact of_decide_eq_true rfl

-- coverage: 3.4.87 | hi_status | Only active second singular has hi, and it loses the p of the assigned sip in ordinary speech.
-- coverage: 3.4.88 | hi_status | Exact locus and extent of the two Vedic marker treatments, compared to the ordinary realization.
-- connects: Panini.Grammar.Personal | Panini.Batch.B062 | hi_status | Extend the ordinary realization to the two Vedic treatments, preserving segmental material everywhere.
theorem hi_status (k : Bool) (a : Agreement) (d : Pada) :
    let base := Personal.realize .lot a d
    material .ordinary a d = base ∧
    material (.vedic k) a d =
      (if a = second ∧ d = .parasmai then {base with pit := k} else base) ∧
    (base.ending = "hi" ↔ a = second ∧ d = .parasmai) ∧
    (base.ending = "hi" →
      (Personal.token .lot a d).affix.map B061.Ending.pit = some true ∧ base.pit = false) := by
  obtain ⟨p,n⟩ := a
  cases k <;> cases p <;> cases n <;> cases d <;> decide

def middleSource (a : Agreement) :=
  (B061.middle .lot (slot a)).text

-- coverage: 3.4.90 | middle_source | Reconstruct the middle commands from B061's actual e-final loṭ stage, defaulting to ām.
-- coverage: 3.4.91 | middle_source | Exactly se and dhve give sva and dhvam instead in the second person.
-- coverage: 3.4.93 | middle_source | At every uttama coordinate substitute ai for the final e of the existing middle form.
-- connects: Panini.Batch.B061 | Panini.Batch.B062 | middle_source | Compare the marker-based e stage and the edited middle ending before stem contact.
theorem middle_source (a : Agreement) :
    let e := middleSource a
    let body := (material .ordinary a .atmane).ending
    e.data.getLast? = some 'e' ∧
    body = String.mk e.data.dropLast ++
      (if a.person = .uttama then "ai" else if e = "se" then "va"
       else if e = "dhve" then "am" else "ām") ∧
    (body = "sva" ↔ a = second) ∧
    (body = "dhvam" ↔ a = ⟨.madhyama,.bahu⟩) := by
  obtain ⟨p,n⟩ := a
  cases p <;> cases n <;> decide +kernel


/-! ### From the selected markers to the stem

The ślu context for juhotyādi yu is supplied. Its reduplicant has
only y and u and does not call for truncation. The two vowel-final
kryādi roots shorten before śnā. For kṛ the intervening u suffix
conditions the first guṇa. Subsequent weak grade is computed later.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.80.htm
https://sanskrit.uohyd.ac.in/cgi-bin/SKT/sktconjug?c=3&lex=MW&q=yu%232
-/

inductive Verb where
  | make | cut | purify | repel
  deriving DecidableEq, Repr

def yuCopy : Option String := do
  let x := B123.advance .shlu (.root 0 (.one ⟨[.y],.u,[]⟩))
  let cs ← (← x.earlier).mapM fun
    | .con .y => some 'y' | .vow .u => some 'u' | _ => none
  return String.mk cs

def classStem (g : B035.Gana) (r : String) : Option B156.Stem := do
  let [x] := B035.vikarana g r none .ordinary (.sarva .kartari) | none
  match x.sign, x.left, x.right with
  | .u, ['k','ṛ'], [] =>
    let b := B175.regular "kf".data .simple {kind := .ardha, first := 'u'}
    return .uAffix (String.mk b)
  | .shna, [c,'ū'], [] => return .sna (B174.change ⟨String.singleton c,'ū',""⟩ {affix := .shna})
  | _, _, _ => none

def base : Verb → Option B156.Stem
  | .make => classStem .tanadi "kṛ"
  | .cut => classStem .kryadi "lū"
  | .purify => classStem .kryadi "pū"
  | .repel => yuCopy.map (.root · "yu")

-- coverage: 3.1.79 | intended_hosts | The u of kṛ leads to karu prior to the personal ending.
-- coverage: 3.1.81 | intended_hosts | Lū and pū receive śnā as regular kryādi verbs.
-- coverage: 7.3.80 | intended_hosts | The u of lu and pu is short before this śnā.
-- coverage: 6.1.10 | intended_hosts | The provided ślu context contributes the earlier yu, making the host reduplicated.
-- connects: Panini.Batch.B035 | Panini.Batch.B174 | intended_hosts | The actual class suffix sign selects the two shortening computations.
-- connects: Panini.Batch.B123 | Panini.Batch.B156 | intended_hosts | Insert the actual reduplicant into a root retaining its history for weak and strong use.
theorem intended_hosts :
    [Verb.make,.cut,.purify,.repel].map (fun r => (base r).map B156.Stem.text) =
      [some "karu",some "lunA",some "punA",some "yuyu"] ∧
    (classStem .bhvadi "lū").isNone ∧ (classStem .bhvadi "pū").isNone := by decide +kernel

/-- The default in B159 and the middle override in B160 precede
the test for a consonant after śnā. The latter uses the present
system's regular branch, where the tense argument has no effect. -/
def expand (s : B156.Stem) (d : Pada) (e : Material) : List Char :=
  let xs := VerbalStem.encode e.ending.data
  match s with
  | .root a r => B159.jhEdit (.doubled a.data r.data) xs
  | b => match d,xs with
    | .atmane, 'J' :: cs =>
      (B160.rewriteJh .ordinary .present .middle (.regular b.text.data) cs).flatten
    | _,_ => B159.jhEdit (.simple b.text.data) xs

-- coverage: 7.1.3 | plural_split | The active jh expands to ant on the three simple bases.
-- coverage: 7.1.4 | plural_split | The abhyasta yu branch has at in place of ant in the active third plural.
-- coverage: 7.1.5 | plural_split | The three non-short-a simple bases before middle jh agree on at.
-- connects: Panini.Batch.B159 | Panini.Batch.B160 | plural_split | Reconcile history and voice at a shared imperative plural slot.
theorem plural_split (r : Verb) :
    let a : Agreement := ⟨.prathama,.bahu⟩
    (base r).map (fun s => expand s .parasmai (material .ordinary a .parasmai)) =
      some (if r = .repel then "atu".data else "antu".data) ∧
    (r ≠ .repel →
      (base r).map (fun s => expand s .atmane (material .ordinary a .atmane)) =
        some "atAm".data) := by cases r <;> decide +kernel

def mergeAi (rest : List Char) : List Char :=
  VerbalStem.encode (VerbalStem.vowelJoin .long .ai rest).data

def augmented (e : Material) (body : List Char) : List Char :=
  match VerbalStem.encode e.augment.data, body with
  | ['A'], 'E' :: xs => mergeAi xs
  | a, xs => a ++ xs

/-- Build one and the same sārvadhātuka ending view for guṇa, the
stem-side edits, and the substitutions or loss of hi. -/
def ending (s : B156.Stem) (d : Pada) (e : Material) : Option B175.Affix := do
  let c :: cs := augmented e (expand s d e) | none
  return VerbalStem.personalAffix e c cs

def asWeak (t : B175.Affix) : B156.Ending :=
  ⟨t.first,String.mk t.rest,if t.ngit then .ngit else .plain,t.sarva⟩

-- coverage: 3.4.89 | first_row | The first-person singular parasmaipada has ni rather than a laṅ am or final u.
-- coverage: 3.4.92 | first_row | The augment and pit treatment jointly feed the strong grade of the first-person imperative.
-- connects: Panini.Batch.B062 | Panini.Batch.B175 | first_row | All six actual augmented endings allow grade even when the middle ai absorbs the adjacent vowel.
theorem first_row (d : Pada) (n : Vacana) :
    let e := material .ordinary ⟨.uttama,n⟩ d
    e.augment = "ā" ∧ e.pit = true ∧
    (e.ending = "ni" ↔ d = .parasmai ∧ n = .eka) ∧
    let t := ending (.uAffix "kar") d e
    t.map B175.Affix.openGrade = some true ∧
    t.map B175.Affix.first = some (if d = .atmane ∧ n = .eka then 'E' else 'A') := by
  cases d <;> cases n <;> decide +kernel


/-! ### Stitch the two sides

The selected verbs never have the optional m/v environment for u
loss. An unexpected non-singleton stem list is treated as failure.
After the stem edits and guṇa, only u or o before a vowel, ā before
ā or ai, suffixal s after u or ī, and the n of ni require attention.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.103.htm
https://vedicreader.com/v/s/6.4.103
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.106.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
https://books.ebalbharati.in/pdfs/901000604.pdf#page=85
-/

def leftContact (l r : List Char) : List Char :=
  let before := fun (x : Sound) => (B126.beforeVowel (.p x)).map (B175.code ·.radical)
  match l.reverse,r with
  | 'A' :: xs, 'A' :: ys => B128.homogeneous xs.reverse .a .long .a .long ys
  | 'A' :: xs, 'E' :: ys => xs.reverse ++ mergeAi ys
  | 'u' :: xs, c :: _ =>
    if B175.vowels.contains c then xs.reverse ++ before .u ++ r else l ++ r
  | 'o' :: xs, c :: _ =>
    if B175.vowels.contains c then xs.reverse ++ before .o ++ r else l ++ r
  | _,_ => l ++ r

def joint (l r : List Char) : List Char :=
  match l.getLast?, r with
  | some x, 's' :: xs =>
    let prior : List B194.Phone :=
      if x = 'u' then [.sound .u] else if x = 'I' then [.sound .i] else []
    let out := (B194.internal .affix prior []).pick false
    l ++ B175.code out :: xs
  | _,_ =>
    let xs := leftContact l r
    match xs.reverse with
    | 'i' :: 'n' :: rest => rest.reverse ++ [B197.inPada rest.reverse,'i']
    | _ => xs

structure Trace where
  input : Material
  weak : Bool
  stem : String
  suffix : String
  word : String
  deriving DecidableEq, Repr

/-- The register here is an input to the local rules. The independently
restricted set of complete commands is defined below. -/
def trace (reg : B062.Register) (r : Verb) (a : Agreement) (d : Pada) :
    Option Trace := do
  let s ← base r
  let e := material reg a d
  let t ← ending s d e
  let weak := asWeak t
  let ch := reg != .ordinary
  let [b] := B156.stems s weak ch | none
  let grade := B175.regular b.data (if r = .repel then .repeated else .simple) t
  let z := B156.suffix s weak ch
  let result ← Phonemes.slpToIAST? (String.mk (joint grade z.data))
  return ⟨e,weak.weak,String.mk grade,z,result⟩

def word (reg : B062.Register) (r : Verb) (a : Agreement) (d : Pada) :=
  (trace reg r a d).map Trace.word

-- coverage: 1.2.4 | vedic_yu | The apit hi is weak, while the p-retaining Vedic hi permits root-final guṇa.
-- coverage: 3.4.88 | vedic_yu | Replay both choices of p on the same reduplicated root and the very same hi.
-- coverage: 6.4.103 | vedic_yu | The non-ṅit Vedic branch gives dhi in the example yuyodhi.
-- coverage: 7.3.84 | vedic_yu | On the copied yu the strong ending produces o, in contrast to weak u.
-- connects: Panini.Batch.B062 | Panini.Batch.B156 | vedic_yu | The seemingly identical hi in the two branches undergoes different editing.
-- connects: Panini.Batch.B062 | Panini.Batch.B175 | vedic_yu | The marker choice acts on the grade and on the following segment independently.
theorem vedic_yu (retain : Bool) :
    trace (.vedic retain) .repel second .parasmai =
      some ⟨⟨"","hi",retain⟩,!retain,
        if retain then "yuyo" else "yuyu",
        if retain then "Di" else "hi",
        if retain then "yuyodhi" else "yuyuhi"⟩ ∧
    trace (.vedic false) .repel second .parasmai =
      trace .ordinary .repel second .parasmai := by cases retain <;> decide +kernel

theorem bare_body_insufficient :
    ¬ ∃ f : String → String, ∀ k,
      word (.vedic k) .repel second .parasmai =
        some (f (material (.vedic k) second .parasmai).ending) := by
  rintro ⟨f,h⟩
  have a := h false
  have b := h true
  rw [word, (vedic_yu false).1] at a
  rw [word, (vedic_yu true).1] at b
  have e : some "yuyuhi" = some "yuyodhi" := a.trans b.symm
  exact (by decide : some "yuyuhi" ≠ some "yuyodhi") e

-- coverage: 6.4.106 | hi_contrast | The unclustered affixal u of kṛ loses hi, unlike root u and the two śnā forms.
-- coverage: 6.4.110 | hi_contrast | The weak context survives hi loss, leaving kuru rather than karu.
-- coverage: 6.4.113 | hi_contrast | Weak hi selects ī on śnā and survives there in both imperatives.
-- connects: Panini.Batch.B156 | Panini.Batch.B175 | hi_contrast | The weak editing of the u suffix and the grade blocker are computed from the same imperative marker.
theorem hi_contrast :
    [Verb.make,.cut,.purify,.repel].map (fun r => trace .ordinary r second .parasmai) =
      ["kuru","lunI","punI","yuyu"].zipWith
        (fun b z => some (Trace.mk ⟨"","hi",false⟩ true b z.1 z.2))
        [("","kuru"),("hi","lunīhi"),("hi","punīhi"),("hi","yuyuhi")] := by decide +kernel


/-! ### Complete in-scope commands and independently listed rows -/

structure Command where
  verb : Verb
  a : Agreement
  d : Pada
  retain : Bool := false
  deriving DecidableEq, Repr

def grid : List Agreement :=
  [Person.prathama,.madhyama,.uttama].flatMap fun p =>
    [Vacana.eka,.dvi,.bahu].map fun n => ⟨p,n⟩

theorem grid_complete (a : Agreement) : a ∈ grid := by
  obtain ⟨p,n⟩ := a
  cases p <;> cases n <;> decide

def special : Command := ⟨.repel,second,.parasmai,true⟩

def inputs (r : Verb) : List Command :=
  (grid.map (fun a => ⟨r,a,.parasmai,false⟩)) ++
  (if r = .repel then [special] else grid.map (fun a => ⟨r,a,.atmane,false⟩))

def roots := [Verb.make,.cut,.purify,.repel]

def inventory := roots.flatMap inputs

def supported (q : Command) : Prop :=
  q = special ∨ (q.retain = false ∧ (q.d = .parasmai ∨ q.verb ≠ .repel))

theorem in_inventory (q : Command) : q ∈ inventory ↔ supported q := by
  obtain ⟨r,a,d,k⟩ := q
  cases r <;> cases d <;> cases k <;>
    simp [inventory, roots, inputs, special, supported, grid_complete]

def utter (q : Command) : Option String :=
  word (if q.retain then .vedic true else .ordinary) q.verb q.a q.d

/-- A supplied Vedic register is accepted only for the illustrated
second singular of yu. In that case keep both branches, in order. -/
def candidates (vedic : Bool) (r : Verb) (a : Agreement) (d : Pada) : List Command :=
  if vedic then
    if r = .repel ∧ a = second ∧ d = .parasmai then [⟨r,a,d,false⟩,special] else []
  else if r = .repel ∧ d = .atmane then [] else [⟨r,a,d,false⟩]

theorem licensed (vedic : Bool) (r : Verb) (a : Agreement) (d : Pada) (k : Bool) :
    ⟨r,a,d,k⟩ ∈ candidates vedic r a d ↔
      (if vedic then r = .repel ∧ a = second ∧ d = .parasmai
       else k = false ∧ (d = .parasmai ∨ r ≠ .repel)) := by
  cases vedic <;> cases r <;> cases d <;> cases k <;> simp [candidates, special] <;>
    split <;> simp_all

theorem vedic_output :
    (candidates true .repel second .parasmai).filterMap utter = ["yuyuhi","yuyodhi"] ∧
    (candidates false .repel second .parasmai).filterMap utter = ["yuyuhi"] ∧
    candidates false .repel second .atmane = [] := by decide +kernel

def rows : Verb → List String
  | .make =>
    ["karotu","kurutām","kurvantu","kuru","kurutam","kuruta","karavāṇi","karavāva","karavāma",
     "kurutām","kurvātām","kurvatām","kuruṣva","kurvāthām","kurudhvam",
     "karavai","karavāvahai","karavāmahai"]
  | .cut =>
    ["lunātu","lunītām","lunantu","lunīhi","lunītam","lunīta","lunāni","lunāva","lunāma",
     "lunītām","lunātām","lunatām","lunīṣva","lunāthām","lunīdhvam",
     "lunai","lunāvahai","lunāmahai"]
  | .purify =>
    ["punātu","punītām","punantu","punīhi","punītam","punīta","punāni","punāva","punāma",
     "punītām","punātām","punatām","punīṣva","punāthām","punīdhvam",
     "punai","punāvahai","punāmahai"]
  | .repel =>
    ["yuyotu","yuyutām","yuyvatu","yuyuhi","yuyutam","yuyuta","yuyavāni","yuyavāva","yuyavāma",
     "yuyodhi"]

-- coverage: 6.4.112 | replay | After śnā the weak endings beginning in a vowel elide ā in the plural and the middle dual.
-- coverage: 8.3.59 | replay | The initial s of sva surfaces as ṣ after u and ī on all three middle stems.
-- coverage: 8.4.2 | replay | Only karavāṇi in the first-person singular active row has the r trigger across intervening vowels and v.
-- connects: Panini.Batch.B062 | Panini.Batch.B126 | replay | Grade feeds glide or expansion with the actual plural and augmented imperative endings.
-- connects: Panini.Batch.B062 | Panini.Batch.B197 | replay | The ā augment and ni of the first person yield the dental or retroflex nasal appropriate to the resulting stem.
-- connects: Panini.Batch.B156 | Panini.Batch.B194 | replay | The u of kuru and the long ī before sva both trigger the internal suffixal change.
theorem replay (r : Verb) :
    (inputs r).map utter = (rows r).map some := by
  cases r <;> decide +kernel


/-! ### Inversion

The independent rows serve as a small dictionary. Its key property
is proved from the derivation theorem, including the multiplicity of
each entry. The inverse does not discard either reading of the three
ambiguous forms.
-/

def words := roots.flatMap rows
def dictionary := inventory.zip words

theorem generated : inventory.map utter = words.map some := by
  simp only [inventory, words, List.map_flatMap, Function.comp_def, replay]

theorem generates (q : Command) (h : supported q) : ∃ w, utter q = some w := by
  have hq : utter q ∈ inventory.map utter := List.mem_map_of_mem ((in_inventory q).mpr h)
  rw [generated] at hq
  obtain ⟨w,_,e⟩ := List.mem_map.mp hq
  exact ⟨w,e.symm⟩

private theorem paired (q : Command) (w : String) (xs : List Command) (ys : List String)
    (h : xs.map utter = ys.map some) :
    (q,w) ∈ xs.zip ys ↔ q ∈ xs ∧ utter q = some w := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq,ih ys h.2]
      by_cases e : q = x
      · simp [e,h.1,eq_comm]
      · simp [e]

theorem entry_iff (q : Command) (w : String) :
    (q,w) ∈ dictionary ↔ supported q ∧ utter q = some w := by
  rw [dictionary, paired q w inventory words generated,in_inventory]

def readings (w : String) : List Command :=
  (dictionary.filter (fun x => x.2 == w)).map Prod.fst

theorem readings_iff (q : Command) (w : String) :
    q ∈ readings w ↔ supported q ∧ utter q = some w := by
  rw [← entry_iff]
  simp [readings]

def ambiguous (r : Verb) : List Command :=
  [⟨r,⟨.prathama,.dvi⟩,.parasmai,false⟩,⟨r,⟨.prathama,.eka⟩,.atmane,false⟩]

def possible (q : Command) : List Command :=
  if q.verb ≠ .repel ∧ q ∈ ambiguous q.verb then ambiguous q.verb else [q]

theorem inventory_size :
    inventory.Nodup ∧ inventory.length = 64 ∧ words.eraseDups.length = 61 ∧
    (words.eraseDups.filter (fun w => (readings w).length != 1)) =
      ["kurutām","lunītām","punītām"] := by decide +kernel

/-- Exactly three active-dual / middle-singular coincidences.
There are no further collisions, even across different roots. -/
theorem recovery (q : Command) (w : String) (hq : supported q) (hw : utter q = some w) :
    readings w = possible q := by
  have h : dictionary.map (fun x => readings x.2) =
      dictionary.map (fun x => possible x.1) := by decide +kernel
  exact List.map_eq_map_iff.mp h (q,w) ((entry_iff q w).mpr ⟨hq,hw⟩)

theorem examples :
    readings "kurutām" = ambiguous .make ∧
    readings "kurutam" = [⟨.make,⟨.madhyama,.dvi⟩,.parasmai,false⟩] ∧
    readings "kurvātām" = [⟨.make,⟨.prathama,.dvi⟩,.atmane,false⟩] ∧
    readings "yuyodhi" = [special] ∧ readings "yuyohi" = [] ∧
    readings "karuhi" = [] ∧ readings "karavāni" = [] ∧ readings "lunāhi" = [] := by
  decide +kernel


/-! ### The subject as a disambiguator

A known number already separates every pair of compatible commands.
Binding an actual subject checks both the number and the reference
of an overt or understood pronoun, with no subject of size zero.
-/

def byNumber (w : String) (n : Vacana) :=
  (readings w).filter fun x => x.a.number == n

theorem number_suffices (q : Command) (w : String) (hq : supported q) (hw : utter q = some w) :
    byNumber w q.a.number = [q] := by
  rw [byNumber,recovery q w hq hw,possible]
  split
  · rename_i h
    have hq' := h.2
    generalize q.verb = r at hq'
    simp only [ambiguous,List.mem_cons,List.not_mem_nil,or_false] at hq'
    rcases hq' with rfl|rfl <;> rfl
  · simp

def understand (w : String) (subject : Personal.Party) (relative : Option B018.Associate) :=
  (readings w).filter fun q => Personal.controller subject relative == some q.a

-- connects: Panini.Grammar.Personal | Panini.Batch.B062 | command_iff | Recognition uses the fully inflected imperative and checks the reference and count of the controller.
theorem command_iff (q : Command) (w : String) (x : Personal.Party)
    (a : Option B018.Associate) :
    q ∈ understand w x a ↔
      (supported q ∧ utter q = some w) ∧
        q.a.person = B018.agree x.id a ∧ Personal.CountFits x.count q.a.number := by
  simp only [understand,List.mem_filter,readings_iff,beq_iff_eq]
  exact and_congr_right fun _ => Personal.controller_iff x a q.a.person q.a.number

theorem understood_unique (q : Command) (w : String) (x : Personal.Party)
    (a : Option B018.Associate) (h : q ∈ understand w x a) :
    understand w x a = [q] := by
  have hd := ((command_iff q w x a).mp h).1
  have hc := beq_iff_eq.mp (List.mem_filter.mp h).2
  rw [understand, hc, recovery q w hd.1 hd.2, possible]
  split
  · rename_i hb
    have hq := hb.2
    generalize q.verb = r at hq
    simp only [ambiguous,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> rfl
  · simp

theorem commands_in_context :
    understand "kurutām" ⟨7,1⟩ none = [⟨.make,⟨.prathama,.eka⟩,.atmane,false⟩] ∧
    understand "kurutām" ⟨7,2⟩ none = [⟨.make,⟨.prathama,.dvi⟩,.parasmai,false⟩] ∧
    understand "kurutām" ⟨7,0⟩ none = [] ∧
    understand "kurutām" ⟨7,2⟩ (some ⟨.yusmad,7,.spoken⟩) = [] ∧
    understand "yuyodhi" ⟨7,1⟩ (some ⟨.yusmad,7,.understood⟩) = [special] ∧
    understand "yuyodhi" ⟨7,1⟩ (some ⟨.yusmad,8,.understood⟩) = [] := by decide +kernel

end Panini.Derivation.ImperativeEndings
