import Panini.Batch.B063
import Panini.Batch.B064
import Panini.Batch.B094
import Panini.Batch.B106
import Panini.Batch.B128
import Panini.Batch.B159
import Panini.Batch.B175
import Panini.Batch.B185
import Panini.Batch.B188
import Panini.Batch.B200
import Panini.Derivation.Feminine
import Panini.Derivation.Register
import Panini.Elision
import Panini.Grammar.Paradigm

/-!
# Vedic designations and brick names in 4.4.120–132

We start from analysed paraphrases. In 125–127 a mantra is represented
by its list of lexical keys, with repetitions allowed. A caller singles
out one intended word. No tokenization or matching against Vedic texts
is attempted. A possessive epithet of the mantra is formed first.
That epithet, in the nominative, supplies the base for a description
of the bricks. Only the second derivation removes its matup. A new
outer matup may then appear. The visible forms below are unaccented
words in isolation, using the regular direct endings in the examples.
The treatment of mūrdhan in the absence of vayas is a prediction of
the default route, not an attestation.

Readings and examples follow the Kāśikā and Nyāsa on these rules
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.123.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.129.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.130.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.132.htm

Supporting rules for possession, stem retention, and the feminine
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.164.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.168.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
-/

namespace Panini.Derivation.RitualBricks

open Batch Grammar
open B094 (Affix Usage Medium)
open B063 (Stri)
open B160 (Direct Count)

structure Setting where
  usage : Usage := .vedicName
  bricks : Bool := true
  medium : Medium := .layingMantra
  wordCase : B106.Vibhakti := .nom
  epithetCase : B106.Vibhakti := .nom
  intended : Bool := true
  deriving DecidableEq, Repr

/-- The selected word is present *in* the mantra. Each occurrence
witnesses the existential condition. The second nominative is a
separate requirement on the completed mantra epithet. -/
def support (e : Setting) (ws : List String) (x : String) : B106.Support :=
  ⟨e.wordCase, .loc, ws.count x, e.intended⟩

def epithet (e : Setting) (ws : List String) (x : String) : B094.Stem :=
  let candidates := B106.possessives (support e ws x) x (.literal .ordinary) false
  ⟨x, if .matup ∈ candidates then [.matup] else []⟩

-- coverage: 5.2.94 | epithet_iff | An intended, actually occurring word in the nominative qualifies for the locative matup description of the mantra.
theorem epithet_iff (e : Setting) (ws : List String) (x : String) :
    (epithet e ws x).affixes = [.matup] ↔
      e.wordCase = .nom ∧ x ∈ ws ∧ e.intended = true := by
  simp [epithet, B106.matup_iff, support, List.count_pos_iff]

def place (e : Setting) (ws : List String) (x : String) : Option B094.Stem :=
  if e.epithetCase = .nom then
    B094.lay e.usage e.bricks e.medium ws (epithet e ws x)
  else none

def licensed (e : Setting) (ws : List String) (x : String) : Prop :=
  e.usage = .vedicName ∧ e.bricks = true ∧ e.medium = .layingMantra ∧
  e.wordCase = .nom ∧ e.epithetCase = .nom ∧ x ∈ ws ∧ e.intended = true

instance (e : Setting) (ws : List String) (x : String) : Decidable (licensed e ws x) := by
  unfold licensed
  infer_instance

def outer (x : String) (ws : List String) : Affix :=
  if x = "aśvin" then .aN
  else if x = "mūrdhan" ∧ "vayas" ∈ ws then .matup
  else .yat

-- coverage: 4.4.125 | placement | Exact scope of the matup deletion and suffix replacement for arbitrary lists, with independent word and epithet cases.
-- connects: Panini.Batch.B106 | Panini.Batch.B094 | placement | The positive count in possession and the actual occurrence in the laying mantra agree for every word list.
theorem placement (e : Setting) (ws : List String) (x : String) :
    place e ws x =
      if licensed e ws x then some ⟨x, [outer x ws]⟩ else none := by
  have h := epithet_iff e ws x
  have key : (epithet e ws x).lemma = x := rfl
  unfold place B094.lay licensed
  rw [key]
  by_cases h₁ : e.epithetCase = .nom
  · by_cases h₂ : (epithet e ws x).affixes = [.matup]
    · obtain ⟨hc, hw, hi⟩ := h.mp h₂
      simp [h₁, h₂, hc, hw, hi, outer]
    · have hn := mt h.mpr h₂
      simp [h₁, h₂, hn, and_assoc]
  · simp [h₁]

inductive Cue where
  | varcas | tejas | payas | retas | asvin | murdhan | vayas
  deriving Repr, DecidableEq

def Cue.slp : Cue → String
  | .varcas => "varcas" | .tejas => "tejas" | .payas => "payas" | .retas => "retas"
  | .asvin => "aSvin" | .murdhan => "mUrDan" | .vayas => "vayas"

def iast (cs : List Char) :=
  String.join (cs.map fun c => if c = 'S' then "ś" else Register.iast [c])

def Cue.key (x : Cue) : String := iast x.slp.toList

def mat : Elision.Term Affix := ⟨.matup, ⟨.m, [.a, .t]⟩⟩

structure History where
  cue : Cue
  inner : Elision.Slot Affix
  suffix : Affix
  deriving Repr, DecidableEq

def history (e : Setting) (ws : List String) (x : Cue) : Option History :=
  match place e ws x.key with
  | some ⟨_, [a]⟩ => some ⟨x, .elided (.named .luk) mat, a⟩
  | _ => none

theorem trace (e : Setting) (ws : List String) (x : Cue) :
    history e ws x =
      if licensed e ws x.key then
        some ⟨x, .elided (.named .luk) mat, outer x.key ws⟩
      else none := by
  rw [history, placement]
  by_cases h : licensed e ws x.key <;> simp [h]

-- connects: Panini.Batch.B094 | Panini.Elision | inner_loss | The original matup persists as a historical label but contributes no sounds, even when a new matup follows.
theorem inner_loss {e : Setting} {ws : List String} {x : Cue} {h : History}
    (hh : history e ws x = some h) :
    h.inner.lumat = some .luk ∧ h.inner.surface = [] ∧
    h.inner.condition .other = some .matup ∧ h.inner.condition .anga = none ∧
    (h.suffix = .matup ↔ x.key = "mūrdhan" ∧ "vayas" ∈ ws) := by
  rw [trace] at hh
  split at hh
  · obtain rfl := Option.some.inj hh
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold outer
    split
    · next he => simp [he]
    · split <;> simp_all
  · contradiction

/-- Feed the actual surface of the inner suffix to the outer rule.
Only the final member mūrdhan needs the matup allomorph here. Its
quantity-neutral edge ends in an and is outside the yavādi sample. -/
def residual (h : History) : List Char :=
  h.cue.slp.toList ++ h.inner.surface.map B175.code

def mEdge : B185.Edge := ⟨[.m, .u, .r, .dh, .a], .n⟩

def attach (b : List Char) (a : Register.Suffix) : List Char :=
  let t := Register.attach (String.mk b) a
  Register.join t.beforeContact t.ending

def History.stems (h : History) : List String :=
  let base := residual h
  let xs := match h.cue, h.suffix with
    | .asvin, .aN =>
      (B159.nBases (.i base.dropLast.dropLast) (.an .other)).map (attach · .an)
    | .murdhan, .yat =>
      (B159.nBases (.a base.dropLast.dropLast) (.ya .other)).map (attach · .yat)
    | .murdhan, .matup => [base ++ (B185.matup B185.sampleYavadi mEdge).map B175.code]
    | _, .yat => [attach base .yat]
    | _, _ => []
  xs.map iast

/-- The u marker matters on the new matup, aṇ is a named trigger
for ṅīp, and yat gives the default ṭāp on these bases. -/
def feminine (a : Affix) (s : String) : Option (String × Stri) :=
  if a = .matup then
    if B063.Base.extended s .ngip ∈ B063.proposals .feminine (.regular s ['u']) then
      some (s, .ngip)
    else none
  else
    let label := match a with
      | .aN => "aṇ" | .yat => "yat" | .nya => "ña" | _ => ""
    let choice := B064.aChoice false .general .vedic {stem := s, suffixName := label}
    match choice with
    | .ngip => some (s.dropRight 1, .ngip)
    | .tap => some (s.dropRight 1, .tap)
    | _ => none

def fWords (a : Affix) (s : String) (d : Direct) (n : Count) : List String :=
  (feminine a s).toList.flatMap fun p => Feminine.inflect p.1 p.2 d n

/-- Accusative plural at pause, corresponding to the object of laying.
This fixes one uniform syntactic frame for comparison. We do not
analyse the Vedic nominative before bhavanti in the text of 4.4.127. -/
def bricks (e : Setting) (ws : List String) (x : Cue) : List String :=
  (history e ws x).toList.flatMap fun h =>
    h.stems.flatMap fun s => fWords h.suffix s .acc .pl

def expected (x : Cue) (hasVayas : Bool) : String :=
  match x with
  | .varcas => "varcasyāḥ" | .tejas => "tejasyāḥ"
  | .payas => "payasyāḥ" | .retas => "retasyāḥ"
  | .asvin => "āśvinīḥ" | .vayas => "vayasyāḥ"
  | .murdhan => if hasVayas then "mūrdhanvatīḥ" else "mūrdhanyāḥ"

private theorem compute (ws : List String) (x : Cue) :
    let h := History.mk x (.elided (.named .luk) mat) (outer x.key ws)
    h.stems = [B094.render x.key h.suffix] ∧
    h.stems.flatMap (fun s => fWords h.suffix s .acc .pl) =
      [expected x (decide ("vayas" ∈ ws))] := by
  by_cases hv : "vayas" ∈ ws <;> simp only [outer, hv, decide_true, decide_false,
    and_true, and_false] <;> cases x <;> decide +kernel

-- coverage: 4.4.126 | brick_forms | For aśvin the aṇ exception feeds first-vowel vṛddhi, in retention and feminine āśvinīḥ.
-- coverage: 4.4.127 | brick_forms | Only selected mūrdhan in a mantra containing vayas gives the outer matup and accusative plural mūrdhanvatīḥ.
-- coverage: 6.4.164 | brick_forms | Aśvin retains in before aṇ outside descent.
-- coverage: 6.4.168 | brick_forms | Without vayas the default y-initial derivative of mūrdhan preserves an in the brick reading.
-- coverage: 8.2.9 | brick_forms | Penultimate a of mūrdhan conditions vat in the new outer matup.
-- coverage: 4.1.6 | brick_forms | Only the new matup supplies the u marker for ṅīp in mūrdhanvatīḥ.
-- coverage: 4.1.15 | brick_forms | The aṇ branch of aśvin separately licenses ṅīp.
-- connects: Panini.Batch.B094 | Panini.Batch.B159 | brick_forms | The two surviving n stems undergo the distinct retention checks after removal of the inner matup.
-- connects: Panini.Batch.B185 | Panini.Batch.B063 | brick_forms | The visible vat uses the matup marker for the feminine decision.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | brick_forms | The two feminine endings on thematic stems yield different accusative plurals.
theorem brick_forms (e : Setting) (ws : List String) (x : Cue) :
    bricks e ws x = if licensed e ws x.key then
      [expected x (decide ("vayas" ∈ ws))] else [] := by
  rw [bricks, trace]
  split
  · simp only [Option.toList_some, List.flatMap_singleton]
    exact (compute ws x).2
  · rfl

-- connects: Panini.Derivation.Register | Panini.Batch.B094 | stem_agreement | On every successful path the independent grade, retention, and matup computation agrees with the batch renderer.
theorem stem_agreement {e : Setting} {ws : List String} {x : Cue} {h : History}
    (hh : history e ws x = some h) :
    h.stems = [B094.render x.key h.suffix] := by
  rw [trace] at hh
  split at hh
  · obtain rfl := Option.some.inj hh
    exact (compute ws x).1
  · contradiction

def cues : List Cue := [.varcas, .tejas, .payas, .retas, .asvin, .murdhan, .vayas]

/-- Test possible intentions against the supplied context. -/
def readBrick (e : Setting) (ws : List String) (w : String) : List Cue :=
  cues.filter fun x => decide (w ∈ bricks e ws x)

theorem readBrick_iff (e : Setting) (ws : List String) (w : String) (x : Cue) :
    x ∈ readBrick e ws w ↔ licensed e ws x.key ∧ w = expected x (decide ("vayas" ∈ ws)) := by
  have hx : x ∈ cues := by cases x <;> decide
  simp only [readBrick, List.mem_filter, hx, true_and, decide_eq_true_eq, brick_forms]
  split <;> simp_all

private theorem spelling (x y : Cue) (b d : Bool) :
    expected x b = expected y d ↔ x = y ∧ (x = .murdhan → b = d) := by
  cases x <;> cases y <;> cases b <;> cases d <;> decide

/-- Context-independent recovery of the intended word. For mūrdhan,
one can also recover whether vayas occurred anywhere in the list. -/
theorem recovery {e f : Setting} {xs ys : List String} {w : String} {x y : Cue}
    (hx : x ∈ readBrick e xs w) (hy : y ∈ readBrick f ys w) :
    x = y ∧ (x = .murdhan → ("vayas" ∈ xs ↔ "vayas" ∈ ys)) := by
  have same := ((readBrick_iff ..).mp hx).2.symm.trans ((readBrick_iff ..).mp hy).2
  simpa using (spelling ..).mp same

-- coverage: 4.4.127 | adding_vayas | For a previously chosen word other than vayas, prepending vayas changes the result exactly for licensed mūrdhan when vayas was absent.
theorem adding_vayas (e : Setting) (ws : List String) (x : Cue) (hx : x ≠ .vayas) :
    bricks e ("vayas" :: ws) x ≠ bricks e ws x ↔
      x = .murdhan ∧ licensed e ws x.key ∧ "vayas" ∉ ws := by
  have ne : x.key ≠ "vayas" := by cases x <;> first | contradiction | decide
  have h : licensed e ("vayas" :: ws) x.key ↔ licensed e ws x.key := by
    simp [licensed, ne]
  rw [brick_forms, brick_forms]
  by_cases he : licensed e ws x.key
  · simp [h, he, spelling]
  · simp [h, he]

theorem same_mantra :
    let ws := ["mūrdhan", "vayas", "prajāpati", "chandas"]
    readBrick {} ws "vayasyāḥ" = [.vayas] ∧
    readBrick {} ws "mūrdhanvatīḥ" = [.murdhan] ∧
    readBrick {} ws "mūrdhanyāḥ" = [] ∧
    readBrick {} ["mūrdhan"] "mūrdhanvatīḥ" = [] ∧
    readBrick {intended := false} ws "vayasyāḥ" = [] ∧
    readBrick {medium := .invocation} ["varcas"] "varcasyāḥ" = [] ∧
    readBrick {} ["aśvin", "aśvin"] "āśvinīḥ" = [.asvin] := by decide +kernel

/-! ## Genitive and possessive designations

Reuse the thematic and feminine routes for related examples. We take
the genitive and nominative labels to specify the source relation.
For the simple possessive examples the intended existence of one
instance in the designated referent is stipulated. We restrict
4.4.128–129 to overt derivatives, excluding supplemental luk. For
haviṣyā use the reduced y cluster of the Kāśikā at 4.4.122. The
general phonetic operation is optional.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.64.htm
-/

inductive Base where
  | duta | raksas | yatu | revati | jagati | havisya | asura
  | nabhas | sahas | tapas | madhu | ojas
  deriving DecidableEq, Repr

def Base.slp : Base → String
  | .duta => "dUta" | .raksas => "rakzas" | .yatu => "yAtu"
  | .revati => "revatI" | .jagati => "jagatI" | .havisya => "havizyA"
  | .asura => "asura" | .nabhas => "naBas" | .sahas => "sahas"
  | .tapas => "tapas" | .madhu => "maDu" | .ojas => "ojas"

def Base.key (b : Base) := iast b.slp.toList

inductive Reading where
  | share | activity | slay | praise | property (magic : Bool)
  | month | body | day
  deriving DecidableEq, Repr

def sense : Reading → B094.Sense ⊕ B094.Referent
  | .share => .inl .share | .activity => .inl .activity
  | .slay => .inl .meansOfSlaying | .praise => .inl .praise
  | .property m => .inl (.property m)
  | .month => .inr .month | .body => .inr .body | .day => .inr .day

def possess (u : Usage) (f : B106.Support) (parts : List String)
    (r : B094.Referent) : List Affix :=
  let key := String.join parts
  if .matup ∈ B106.possessives f key (.literal .ordinary) false then
    B094.possess u parts r
  else []

-- connects: Panini.Batch.B106 | Panini.Batch.B094 | possess_iff | The Vedic alternatives use the matup sense with real presence and intention even when the selected suffix itself differs.
theorem possess_iff (u : Usage) (f : B106.Support) (parts : List String)
    (r : B094.Referent) (a : Affix) :
    a ∈ possess u f parts r ↔
      f.baseCase = .nom ∧ (f.relatedCase = .gen ∨ f.relatedCase = .loc) ∧
      0 < f.count ∧ f.intended = true ∧ a ∈ B094.possess u parts r := by
  simp only [possess, B106.matup_iff]
  split <;> simp_all [and_assoc]

def choose (u : Usage) (k : B106.Vibhakti) (b : Base) (r : Reading) : List Affix :=
  match sense r with
  | .inl s => B094.choose u (if k = .gen then .genitive else .other) b.key s
  | .inr ref => possess u ⟨k, .loc, 1, true⟩ [b.key] ref

def required (r : Reading) : B106.Vibhakti :=
  match sense r with
  | .inl _ => .gen | .inr _ => .nom

theorem frame (u : Usage) (k : B106.Vibhakti) (b : Base) (r : Reading) :
    choose u k b r =
      if u = .vedicName ∧ k = required r then choose .vedicName (required r) b r else [] := by
  cases r <;> cases u <;> cases k <;> rfl

def reduceY (xs : List Char) : List Char :=
  match xs.reverse with
  | 'a' :: 'y' :: 'y' :: 'z' :: rev =>
    let pair := (B200.clusterChoices .«ṣ» .y .y).find? (fun ys => ys.length == 2)
    match pair with
    | some ys => rev.reverse ++ ys.map B175.code ++ ['a']
    | none => xs
  | _ => xs

/-- The treatments of o from final u before y and before a are
inherited from Register. Kha expands to īna on the selected bases. -/
def thematic (base : String) : Affix → String
  | .aN => iast (attach base.toList .an)
  | .nya => iast (attach base.toList .nya)
  | .yat => iast (reduceY (attach base.toList .yat))
  | .yal => iast (attach base.toList .ya)
  | .kha => iast (B158.aiEdit (.tad .kha) base.toList ++ B159.expandInitial ['K','a'])
  | other => B094.render (iast base.toList) other

def forms (u : Usage) (k : B106.Vibhakti) (b : Base) (r : Reading) : List String :=
  (choose u k b r).flatMap fun a =>
    let s := thematic b.slp a
    match r with
    | .slay | .property true | .body => fWords a s .nom .sg
    | .month => Paradigm.forms (s.dropRight 1) .masc .nom .sg
    | _ => Paradigm.forms (s.dropRight 1) .neuter .nom .sg

-- coverage: 4.4.120 | messenger | Dūta's allotted share and activity coincide as dūtyam only in the Vedic genitive frame.
-- connects: Panini.Batch.B094 | Panini.Grammar.Paradigm | messenger | The two source interpretations yield the same integrated neuter word.
theorem messenger (u : Usage) (k : B106.Vibhakti) :
    forms u k .duta .share = forms u k .duta .activity ∧
    forms u k .duta .activity = (if u = .vedicName ∧ k = .gen then ["dūtyam"] else []) := by
  cases u <;> cases k <;> decide +kernel

-- coverage: 4.4.121 | crossed | The means-of-slaying derivatives give feminine rakṣasyā and yātavyā. Genitive rakṣas and possessive rakṣas converge.
-- coverage: 4.4.128 | crossed | Rakṣas designating a body yields rakṣasyā under nominative support, with no exchange of source cases.
-- connects: Panini.Derivation.Register | Panini.Derivation.Feminine | crossed | Yātu passes through o and av before ya with a feminine ending after it.
theorem crossed (k : B106.Vibhakti) :
    forms .vedicName k .raksas .slay = (if k = .gen then ["rakṣasyā"] else []) ∧
    forms .vedicName k .raksas .body = (if k = .nom then ["rakṣasyā"] else []) ∧
    forms .vedicName k .yatu .slay = (if k = .gen then ["yātavyā"] else []) := by
  cases k <;> decide +kernel

-- coverage: 4.4.122 | praise | The three praise names lose the final vowel and the last shows the selected simplified y cluster.
-- connects: Panini.Batch.B158 | Panini.Batch.B200 | praise | The two adjacent y sounds exposed by ā deletion permit the short cluster in haviṣyam.
theorem praise :
    attach Base.havisya.slp.toList .yat = "havizyya".toList ∧
    [Base.revati, .jagati, .havisya].flatMap (fun b => forms .vedicName .gen b .praise) =
      ["revatyam", "jagatyam", "haviṣyam"] := by decide +kernel

-- coverage: 4.4.123 | asura | Ordinary possession yields neuter asuryam for the vessel example.
-- coverage: 4.4.124 | asura | Māyā requires aṇ, yielding strengthened feminine āsurī under ṅīp.
-- connects: Panini.Batch.B094 | Panini.Batch.B064 | asura | The special property reading supplies a different suffix and thus the named trigger for feminine ī.
theorem asura (m : Bool) :
    forms .vedicName .gen .asura (.property m) =
      [if m then "āsurī" else "asuryam"] := by cases m <;> decide +kernel

-- coverage: 4.4.128 | months | Overt month names from nabhas, sahas, tapas and madhu use the masculine singular ending.
-- coverage: 4.4.129 | months | Madhu has both yat and ña in the month and body senses. The same stems take distinct inflection in the two readings.
-- connects: Panini.Derivation.Register | Panini.Grammar.Paradigm | months | The earlier two madhu stems supply the full month names with the masculine nominative.
theorem months :
    [Base.nabhas, .sahas, .tapas, .madhu].flatMap (fun b => forms .vedicName .nom b .month) =
      ["nabhasyaḥ", "sahasyaḥ", "tapasyaḥ", "madhavyaḥ", "mādhavaḥ"] ∧
    forms .vedicName .nom .madhu .month =
      (Register.stems .vedic ⟨"maDu", .month⟩ .nom).map (· ++ "ḥ") ∧
    forms .vedicName .nom .madhu .body = ["madhavyā", "mādhavā"] := by decide +kernel

-- coverage: 4.4.130 | two_days | Kha supplies a second neuter name for a day with ojas but no second feminine body form.
-- connects: Panini.Batch.B094 | Panini.Batch.B159 | two_days | Only the day reading expands kha to īna on ojas.
theorem two_days :
    forms .vedicName .nom .ojas .day = ["ojasyam", "ojasīnam"] ∧
    forms .vedicName .nom .ojas .body = ["ojasyā"] ∧
    forms .vedicName .nom .madhu .day = [] := by decide +kernel

/-! ## Two-member possessive compounds

For 4.4.131–132 we take the two explicit affixes yal and kha, as in
https://akshara.ru/sutraani/4/4/132 . The additional yat mentioned
under ca in one text of the Kāśikā is outside this reading. The two
suffixes are available for each first member. We assume the first
member has pada status and apply the ru rule before the voiced bh.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm
-/

-- coverage: 4.4.131 | bhaga_gate | Yal requires both ends of the compound and an intended possession with positive count and suitable cases.
-- coverage: 4.4.132 | bhaga_gate | Kha shares precisely the same lexical and possessive conditions as yal in this two-affix reading.
-- connects: Panini.Batch.B106 | Panini.Batch.B094 | bhaga_gate | Any two input strings are tested for the source relation and both lexical boundaries.
theorem bhaga_gate (u : Usage) (f : B106.Support) (x y : String) (a : Affix) :
    a ∈ possess u f [x, y] .other ↔
      f.baseCase = .nom ∧ (f.relatedCase = .gen ∨ f.relatedCase = .loc) ∧
      0 < f.count ∧ f.intended = true ∧ u = .vedicName ∧
      (x = "veśas" ∨ x = "yaśas") ∧ y = "bhaga" ∧ (a = .yal ∨ a = .kha) := by
  rw [possess_iff]
  have h : a ∈ B094.possess u [x, y] .other ↔
      u = .vedicName ∧ (x = "veśas" ∨ x = "yaśas") ∧ y = "bhaga" ∧
      (a = .yal ∨ a = .kha) := by
    cases u with
    | elsewhere => simp [B094.possess]
    | vedicName => simp [B094.possess, and_assoc]
  rw [h]

inductive First where
  | vesas | yasas | ojas
  deriving DecidableEq, Repr

def First.front : First → String
  | .vesas => "veS" | .yasas => "yaS" | .ojas => "oj"

def First.key (r : First) := iast (r.front.toList ++ ['a', 's'])

def junction (front : List Char) : List Char :=
  match B188.ruAt true (front ++ ['a']) 's' with
  | .ru => B128.ruJoin front .ru 'B' "aga".toList .ordinary .low
  | .plain c => front ++ ['a', c] ++ "Baga".toList

-- coverage: 6.1.114 | junction_o | Word-final s after short a supplies ru before bh, hence o before bhaga.
-- connects: Panini.Batch.B188 | Panini.Batch.B128 | junction_o | The marked ru from final s supplies the input to the haś operation for every stem ending in as.
theorem junction_o (front : List Char) :
    junction front = front ++ "oBaga".toList := by
  unfold junction
  rw [(B188.ruBoundary _).1]
  exact (B128.before_hash front "aga".toList 'B' (by decide) .ordinary .low).2.1

def bhaga (u : Usage) (f : B106.Support) (r : First) : List (Affix × String) :=
  (possess u f [r.key, "bhaga"] .other).map fun a =>
    (a, thematic (String.mk (junction r.front.toList)) a)

def person : B106.Support := ⟨.nom, .loc, 1, true⟩

def bhagaWords (r : First) : List String :=
  (bhaga .vedicName person r).flatMap fun p =>
    Paradigm.forms (p.2.dropRight 1) .masc .nom .sg

-- coverage: 4.4.131 | bhaga_forms | Yal after the as plus bh junction gives both veśobhagyaḥ and yaśobhagyaḥ, excluding ojas.
-- coverage: 4.4.132 | bhaga_forms | Kha supplies the alternative masculine forms veśobhagīnaḥ and yaśobhagīnaḥ on the same inputs.
-- connects: Panini.Batch.B094 | Panini.Batch.B159 | bhaga_forms | The independent sandhi and expansion of kha agree with the earlier compound renderer on all three test initials.
-- connects: Panini.Batch.B128 | Panini.Grammar.Paradigm | bhaga_forms | The internal o junction is preserved in the fully inflected nominatives.
theorem bhaga_forms (r : First) :
    (bhaga .vedicName person r).map Prod.snd = B094.bhagaStems r.key ∧
    bhagaWords r = match r with
      | .vesas => ["veśobhagyaḥ", "veśobhagīnaḥ"]
      | .yasas => ["yaśobhagyaḥ", "yaśobhagīnaḥ"]
      | .ojas => [] := by
  cases r <;> decide +kernel

/-- A surface stem recovers both the initial member and the affix
in the two-affix analysis. The support count itself can vary. -/
theorem bhaga_recovery {u v : Usage} {f g : B106.Support} {r s : First}
    {a b : Affix} {w : String}
    (hx : (a, w) ∈ bhaga u f r) (hy : (b, w) ∈ bhaga v g s) :
    r = s ∧ a = b := by
  have restrict {t : Usage} {p : B106.Support} {q : First} {z : Affix}
      (h : (z, w) ∈ bhaga t p q) : (z, w) ∈ bhaga .vedicName person q := by
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    obtain ⟨_, _, _, _, _, hk, _, ha⟩ := (bhaga_gate ..).mp hi
    exact List.mem_map.mpr ⟨i,
      (bhaga_gate ..).mpr ⟨rfl, Or.inr rfl, by decide, rfl, rfl, hk, rfl, ha⟩, he⟩
  have legal (x : First) : bhaga .vedicName person x = match x with
      | .vesas => [(.yal, "veśobhagya"), (.kha, "veśobhagīna")]
      | .yasas => [(.yal, "yaśobhagya"), (.kha, "yaśobhagīna")]
      | .ojas => [] := by cases x <;> decide +kernel
  have x := restrict hx
  have y := restrict hy
  rw [legal] at x y
  cases r <;> cases s <;> simp at x y ⊢ <;>
    rcases x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases y with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> first | rfl | contradiction

/-! ## Recovering the source case and reading

For simple bases the interpretation determines the source case.
Filtering at that case therefore suffices even when the caller
has no information about the source case. -/

def readings : List Reading :=
  [.share, .activity, .slay, .praise, .property false, .property true, .month, .body, .day]

def explain (u : Usage) (b : Base) (w : String) : List Reading :=
  readings.filter fun r => decide (w ∈ forms u (required r) b r)

theorem explain_iff (u : Usage) (k : B106.Vibhakti) (b : Base) (w : String) (r : Reading) :
    r ∈ explain u b w ∧ k = required r ↔ w ∈ forms u k b r := by
  have hr : r ∈ readings := by
    cases r with
    | property m => cases m <;> decide
    | _ => decide
  simp only [explain, List.mem_filter, hr, true_and, decide_eq_true_eq]
  by_cases hk : k = required r
  · simp [hk]
  · have empty : choose u k b r = [] := by rw [frame]; simp [hk]
    simp [hk, forms, empty]

theorem ambiguities :
    explain .vedicName .duta "dūtyam" = [.share, .activity] ∧
    explain .vedicName .raksas "rakṣasyā" = [.slay, .body] ∧
    (explain .vedicName .raksas "rakṣasyā").map required = [.gen, .nom] ∧
    explain .vedicName .madhu "madhavyā" = [.body] ∧
    explain .vedicName .madhu "mādhavaḥ" = [.month] ∧
    explain .vedicName .ojas "ojasīnam" = [.day] ∧
    explain .elsewhere .ojas "ojasīnam" = [] := by decide +kernel

end Panini.Derivation.RitualBricks
