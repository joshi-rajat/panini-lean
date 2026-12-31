import Panini.Whole.BhujExamples
import Panini.Certified.LexicalChanges

/-!
# One bathing action before a present motion

Dhātupāṭha 2.47, ṣṇā (śauce), adādi, low ā: https://thevyasa.in/dhatupatha/
The Tattvabodhinī on 3.4.21 illustrates snātvā pītvā bhuktvā vrajati.
Each qualifying action is earlier than the motion. The order of mention
makes no additional assertion about the order of the modifiers.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm

For the initial cluster use 6.1.64, followed by the loss of the conditioning
of retroflexion. The second step assumes the analysis of this lexical ṇ as a
conditioned n. Compare the worked ṣṇā example under 3.4.70 at
https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/
and the sources of the imported certificates for 6.1.64 and 8.4.41.
The general iṭ site and the lexical ban use
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm .

Scope: a single, unprefixed, noniterative snā, first in the spoken sequence,
then any chain supported by Bhuj, ending in the same agent's vrajati.
Ordinary register, unaccented joined IAST. Input supplies the dictionary,
episode endpoints (inclusive ticks), participant IDs, context and outstanding
dependencies. Participant-order contexts are excluded on the bathing side.
Context words are conditions, outside the printed span. No lyap, Vedic snātvī,
or extensions for non-prior actions. All ambiguity of the continuation is kept.
-/

namespace Panini.Whole.Bath
open Batch Certified Derivation Grammar

/-! ## Lexical and marked forms -/

def entry : ItMarkers.Lexeme :=
  ⟨"snā", [.c .ss, .c (.stop .retroflex .nasal), Bhuj.low .aa]⟩

def log := Markers.parse .root entry.citation
def recital := Markers.audible log

/-- Keep the teaching vowel and accent before changing the consonants. -/
def citation : List B008.Phone → Option AugmentBans.Citation
  | [.c p, .c q, .v .aa .anudatta false] =>
      some ⟨[.c (Markers.letter p), .c (Markers.letter q)], .longA, [], .low⟩
  | _ => none

/-- The only phones needed in this projection. The alignment proof below
checks the source pointwise, so no unrecognized phone has been skipped. -/
def project : B008.Phone → Option B126.Phone
  | .c .ss => some (.p .«ṣ»)
  | .c (.stop .retroflex .nasal) => some (.p .«ṇ»)
  | .v .aa _ false => some .aa
  | _ => none

def initial : LexicalChanges.Initial :=
  let ps := recital.filterMap project
  ⟨.lexicalRoot, ps.headD (.p .s), ps.tail, B126.rootStart .lexicalRoot ps⟩

def contact (neighbor : Sound) : Consonants.Contact := ⟨.n, neighbor, true, .internal, false, .«ṇ»⟩

/-- Recompute the nasal's environment after the sibilant substitution.
The contact test on the citation is a check on its representation. -/
def cluster : List Char :=
  match initial.out with
  | [.p onset, .p nasal, .aa] =>
    [B175.code onset, B175.code (if Consonants.runRetro (contact onset) then nasal else .n)]
  | _ => []

def rootSLP := cluster ++ ['A']

structure Normalized : Prop where
  source : Markers.source log = entry.citation
  audible : recital = entry.citation
  raw : Markers.spell recital = "ṣṇā"
  aligned : recital.map project = (initial.first :: initial.rest).map some
  accent : citation recital = some ⟨[.c "ṣ",.c "ṇ"], .longA, [], .low⟩
  dental : LexicalChanges.DentalS initial
  conditioned : Consonants.retroSpec (contact .«ṣ»)
  lost : ¬ Consonants.retroSpec (contact .s)
  root : Phonemes.slpToIAST? (String.mk rootSLP) = some entry.entry

theorem normalized : Normalized := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, (LexicalChanges.exactDentalS.iff_spec _).mp rfl,
    (Consonants.exactRetroflex.iff_spec _).mp rfl, ?_, rfl⟩
  rw [← Consonants.exactRetroflex.iff_spec]
  exact Bool.false_ne_true

def secondary := Absolutives.assigns (Bhuj.designation .ktva) .ardhadhatuka

def offer : AugmentChoices.Query :=
  {root := String.mk rootSLP, onset := Bhuj.initial .ktva, tail := Bhuj.rest .ktva,
   affix := .ktva, category := if secondary then .ardha else .other, gana := 2,
   out := 'i' :: Bhuj.slp .ktva}

def boundary : AugmentBans.Input :=
  {root := .lex entry.entry, host := entry.entry, affix := .krt "ktvā",
   suffix := Bhuj.suffixText .ktva, citation := citation recital,
   kit := (Bhuj.tags .ktva).contains 'k'}

def addIt := AugmentChoices.defaultRun offer &&
  !AugmentBans.run AugmentBans.low (AugmentBans.trial boundary)

def keepK (i : Bool) := (Bhuj.tags .ktva).contains 'k' &&
  !Retention.suppress (Bhuj.suppress i)

def after (i k : Bool) : StemChanges.Affix :=
  {tag := .ktva, sounds := (if i then ['i'] else []) ++ Bhuj.slp .ktva,
   marks := if k then Bhuj.tags .ktva else [], secondary, it := i}

def dropSite (i k : Bool) : StemChanges.Edge :=
  {left := cluster, last := 'A', following := after i k, out := cluster}

def lengthSite (i k : Bool) : StemChanges.LongSite :=
  {left := cluster, last := 'A', following := after i k, entry := .other,
   out := cluster ++ ['I']}

def chooseStem (i k : Bool) :=
  if StemChanges.aLopa (dropSite i k) then (dropSite i k).out
  else if StemChanges.ghuI (lengthSite i k) then (lengthSite i k).out
  else rootSLP

/-- Exhaustion of the competing stem operations for this lexical entry
and this affix, including the environment that an inserted i would create. -/
def Stem (i k : Bool) (s : List Char) : Prop :=
  (StemChanges.ALopa (dropSite i k) ∧ s = cluster) ∨
  (¬ StemChanges.ALopa (dropSite i k) ∧
    ((StemChanges.GhuI (lengthSite i k) ∧ s = cluster ++ ['I']) ∨
     (¬ StemChanges.GhuI (lengthSite i k) ∧ s = rootSLP)))

theorem stem_iff (i k : Bool) (s : List Char) : Stem i k s ↔ s = chooseStem i k := by
  rw [Stem, ← StemChanges.exactALopa.iff_spec, ← StemChanges.exactGhuI.iff_spec,
    chooseStem]
  cases StemChanges.aLopa (dropSite i k) <;> cases StemChanges.ghuI (lengthSite i k) <;>
    simp [dropSite, lengthSite]

structure Receipt where
  inserted : Bool
  kit : Bool
  stem : List Char
  word : String
  deriving DecidableEq, Repr

def realize : Option Receipt :=
  let i := addIt
  let k := keepK i
  let s := chooseStem i k
  if Bhuj.avyaya .ktva then
    (Phonemes.slpToIAST? (String.mk (s ++ (after i k).sounds))).map (Receipt.mk i k s)
  else none

structure Formed (r : Receipt) : Prop where
  lexical : Normalized
  marked : Bhuj.Affix .ktva
  sounds : Phonemes.slpToIAST? (String.mk (AugmentChoices.body offer)) = some boundary.suffix
  positive : AugmentChoices.DefaultIt offer
  prohibition : AugmentBans.Low (AugmentBans.trial boundary)
  augment : r.inserted = true ↔
    AugmentChoices.DefaultIt offer ∧ ¬ AugmentBans.Low (AugmentBans.trial boundary)
  surviving : r.kit = true ↔
    'k' ∈ Bhuj.tags .ktva ∧ ¬ Retention.setKtva (Bhuj.suppress r.inserted)
  base : Stem r.inserted r.kit r.stem
  stable : Bhuj.Indeclinable .ktva
  print : Phonemes.slpToIAST? (String.mk (r.stem ++ (after r.inserted r.kit).sounds)) =
    some r.word

def standard : Receipt := ⟨false, true, ['s','n','A'], "snātvā"⟩

theorem formed : Formed standard := by
  have ban := (AugmentBans.exactLow.iff_spec (AugmentBans.trial boundary)).mp rfl
  refine ⟨normalized, Bhuj.affix _, rfl, (AugmentChoices.exactDefault.iff_spec _).mp rfl,
    ban, ?_, ?_, (stem_iff ..).mpr rfl, Bhuj.stable _, rfl⟩
  · exact ⟨fun h => Bool.false_ne_true h |>.elim, fun h => (h.2 ban).elim⟩
  · rw [Bhuj.hypothetical]
    exact ⟨fun _ => ⟨.head _, Bool.false_ne_true⟩, fun _ => rfl⟩

theorem forced (r : Receipt) (h : Formed r) : r = standard := by
  rcases r with ⟨i,k,s,w⟩
  have hi : i = false := Bool.eq_false_iff.mpr fun e => (h.augment.mp e).2 h.prohibition
  subst i
  have hk : k = true := h.surviving.mpr ⟨.head _, fun p => Bool.false_ne_true
    ((Bhuj.hypothetical false).mp p)⟩
  subst k
  have hs : s = chooseStem false true := (stem_iff ..).mp h.base
  subst s
  have hw : "snātvā" = w := Option.some.inj h.print
  subst w
  rfl

theorem realize_iff (r : Receipt) : realize = some r ↔ Formed r := by
  rw [show realize = some standard from rfl, Option.some.injEq]
  exact ⟨by rintro rfl; exact formed, fun h => (forced r h).symm⟩

/-- The rejected iṭ path would change both the k status and the vowel site.
Unlike drinking pā, snā has no 6.4.66 ī on the actual path. -/
theorem contrast :
    Retention.setKtva (Bhuj.suppress true) ∧
    StemChanges.ALopa (dropSite true (keepK true)) ∧
    ¬ StemChanges.ALopa (dropSite addIt (keepK addIt)) ∧
    ¬ StemChanges.GhuI (lengthSite addIt (keepK addIt)) ∧
    StemChanges.GhuI (Bhuj.drinkSite .ktva) := by
  rw [Bhuj.hypothetical, ← StemChanges.exactALopa.iff_spec,
    ← StemChanges.exactALopa.iff_spec, ← StemChanges.exactGhuI.iff_spec,
    ← StemChanges.exactGhuI.iff_spec]
  exact ⟨rfl, rfl, Bool.false_ne_true, Bool.false_ne_true, rfl⟩

/-! ## Same agent, strict priority and the veto on this very formation -/

structure Scene where
  onward : Bhuj.Scene
  adadi : List ItMarkers.Lexeme
  bather : Nat
  first : Nat
  last : Nat
  context : List (String × Nonfinite.Scope) := []
  waiting : List Nat := []

def sequence (x : Scene) (negative : Bool) : Nonfinite.Sequence :=
  let base : Nonfinite.Input := {root := .other 2047, out := .defer}
  let parts := Nonfinite.attach base .ktva
  {i := {base with out := if negative then .block parts else .build parts},
   agent := x.bather, mainAgent := x.onward.main.party.id,
   time := x.last, mainTime := x.onward.main.whenHere.start,
   upapadas := x.context, unfilled := x.waiting}

def eligible (x : Scene) :=
  Bhuj.listed x.adadi entry && decide (x.first ≤ x.last) &&
    x.context.all (fun p => p.2 != .participantOrder) &&
    Nonfinite.earlier (sequence x false) && !Nonfinite.veto (sequence x true)

def Licensed (x : Scene) :=
  ItMarkers.rootSpec ⟨[x.adadi],entry,.action⟩ ∧ x.first ≤ x.last ∧
  (∀ p ∈ x.context, p.2 ≠ .participantOrder) ∧
  Nonfinite.EarlierSpec (sequence x false) ∧ ¬ Nonfinite.VetoSpec (sequence x true)

theorem license (x : Scene) : eligible x = true ↔ Licensed x := by
  simp [eligible, Bhuj.listed, Licensed, ItMarkers.exactRoot.iff_spec,
    Nonfinite.exactEarlier.iff_spec, ← Bool.not_eq_true, Nonfinite.exactVeto.iff_spec,
    List.all_eq_true, and_assoc]

/-- These are solely input conditions. No suffix, surface word or path is
required from the caller. -/
def Related (x : Scene) :=
  x.bather = x.onward.main.party.id ∧ x.last < x.onward.main.whenHere.start ∧
    ∀ p ∈ x.context, p.2 ≠ .actionOrder

def Prior (x : Scene) :=
  entry ∈ x.adadi ∧ x.first ≤ x.last ∧
  (∀ p ∈ x.context, p.2 ≠ .participantOrder) ∧ Related x ∧
  ((∃ p ∈ x.context, p.1 = "yad") → x.waiting ≠ [])

theorem prior_iff (x : Scene) : Licensed x ↔ Prior x := by
  have root : ItMarkers.rootSpec ⟨[x.adadi],entry,.action⟩ ↔ entry ∈ x.adadi :=
    (ItMarkers.exactRoot.iff_spec _).symm.trans (Bhuj.root ..)
  have pos : Nonfinite.EarlierSpec (sequence x false) ↔ Related x := by
    simp [Nonfinite.EarlierSpec, Nonfinite.Prior, Nonfinite.Takes, Nonfinite.Form,
      Nonfinite.attach, sequence, Related]
  have neg : Nonfinite.VetoSpec (sequence x true) ↔
      (∃ p ∈ x.context, p.1 = "yad") ∧ x.waiting = [] ∧ Related x := by
    simp [Nonfinite.VetoSpec, Nonfinite.Prior, Nonfinite.Blocks, Nonfinite.Form,
      Nonfinite.attach, sequence, Related]
  rw [Licensed, Prior, root, pos, neg]
  exact ⟨fun ⟨e,a,b,c,d⟩ => ⟨e,a,b,c,fun y h => d ⟨y,h,c⟩⟩,
    fun ⟨e,a,b,c,d⟩ => ⟨e,a,b,c,fun h => d h.1 h.2.1⟩⟩

/-! ## From the proposal to the complete joined text

The predictor uses the next lexical block. In contrast, evidence checks
the actual first sound of the derived continuation and the last of the
derived gerund. In this domain the contacts are ā + v, ā + p or ā + bh.
-/

structure Path where
  bath : Receipt
  right : Bhuj.Next
  choices : List Bhuj.Choice
  deriving DecidableEq, Repr

def path (x : Scene) (r : Receipt) (cs : List Bhuj.Choice) : Path :=
  ⟨r, Bhuj.next x.onward.blocks, cs⟩

def extend (x : Scene) (r : Receipt) (z : List Bhuj.Choice × String) :=
  (path x r z.1, r.word ++ z.2)

def run (x : Scene) : List (Path × String) :=
  if eligible x then
    match realize with
    | some r => (Bhuj.run x.onward).map (extend x r)
    | none => []
  else []

def Derives (x : Scene) (p : Path) (w : String) :=
  Licensed x ∧ Formed p.bath ∧
  ∃ t, Bhuj.Derives x.onward.main x.onward.blocks p.choices t ∧
    Bhuj.readHead t = some p.right ∧ p.bath.word.data.getLast? = some 'ā' ∧
    Bhuj.Quiet p.right ∧ w = p.bath.word ++ t

theorem next_sound {x : Scene} {cs : List Bhuj.Choice} {t : String}
    (h : Bhuj.Derives x.onward.main x.onward.blocks cs t) :
    Bhuj.readHead t = some (Bhuj.next x.onward.blocks) := by
  obtain ⟨a,rfl⟩ := (Bhuj.normal ..).mp h
  exact Bhuj.preview a

theorem extend_ok (x : Scene) (g : Licensed x) (cs : List Bhuj.Choice) (t : String)
    (m : Bhuj.Derives x.onward.main x.onward.blocks cs t) :
    Derives x (path x standard cs) (standard.word ++ t) :=
  ⟨g, formed, t, m, next_sound (x := x) m, rfl, Bhuj.quiet _, rfl⟩

theorem expanded (x : Scene) (g : Licensed x) :
    run x = (Bhuj.run x.onward).map (extend x standard) := by
  rw [run, if_pos ((license x).mpr g), (realize_iff _).mpr formed]

-- connects: Panini.Certified.Nonfinite | Panini.Whole.BhujGrammar | exact | Require the bath and all later modifiers to be licensed against the same motion and verify the intervening sound contact.
theorem exact (x : Scene) (p : Path) (w : String) : (p,w) ∈ run x ↔ Derives x p w := by
  constructor
  · intro m
    by_cases g : Licensed x
    · rw [expanded x g] at m
      obtain ⟨⟨cs,t⟩,mt,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact extend_ok x g cs t ((Bhuj.exact ..).mp mt)
    · rw [run, if_neg (fun e => g ((license x).mp e))] at m
      contradiction
  · rcases p with ⟨r,e,cs⟩
    rintro ⟨g,f,t,h,hd,_,_,rfl⟩
    have hr : r = standard := forced _ f
    have he : e = Bhuj.next x.onward.blocks :=
      Option.some.inj (hd.symm.trans (next_sound (x := x) h))
    subst r e
    rw [expanded x g]
    exact List.mem_map.mpr ⟨(cs,t), (Bhuj.exact ..).mpr h, rfl⟩

def Accepts (x : Scene) := Prior x ∧ Bhuj.Accepts x.onward.main x.onward.blocks

theorem progress (x : Scene) : Accepts x ↔ ∃ p w, Derives x p w := by
  constructor
  · rintro ⟨g,m⟩
    obtain ⟨cs,t,h⟩ := (Bhuj.grammar.progress x.onward).mp m
    exact ⟨_,_,extend_ok x ((prior_iff x).mpr g) cs t h⟩
  · rintro ⟨p,_,g,_,t,h,_⟩
    exact ⟨(prior_iff x).mp g, (Bhuj.grammar.progress x.onward).mpr ⟨p.choices,t,h⟩⟩

def grammar : Pass Scene Path String where
  accepts := Accepts
  allows := Derives
  run := run
  checked := exact
  progress := progress

theorem outputs (x : Scene) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ p, Derives x p w := Pass.realizes ..

/-- All loops are finite list traversals. The Bhuj recursion decreases on
the block list. Adding the bath costs one mapping over its results and
does not multiply the number of branches. -/
theorem number (x : Scene) :
    (grammar.outputs x).length = if eligible x then Bhuj.count x.onward else 0 := by
  change ((run x).map Prod.snd).length = _
  rw [List.length_map, run, (realize_iff _).mpr formed]
  split
  · change ((Bhuj.run x.onward).map (extend x standard)).length = _
    have h := (Bhuj.number x.onward).2
    change ((Bhuj.run x.onward).map Prod.snd).length = _ at h
    rw [List.length_map] at h ⊢
    exact h
  · rfl

/-! ## Read one supplied text without generating the Cartesian product -/

def cut (r : Receipt) (w : String) :=
  if r.word.data.isPrefixOf w.data then some (String.mk (w.data.drop r.word.data.length))
  else none

theorem cut_iff (r : Receipt) (w t : String) : cut r w = some t ↔ w = r.word ++ t := by
  constructor
  · intro h
    unfold cut at h
    split at h
    · rename_i pre
      obtain ⟨cs,ed⟩ := List.isPrefixOf_iff_prefix.mp pre
      rw [← ed, List.drop_left, Option.some.injEq] at h
      subst t
      exact String.ext ed.symm
    · contradiction
  · rintro rfl
    rw [cut, String.data_append, if_pos (List.isPrefixOf_iff_prefix.mpr
      (List.prefix_append _ _)), List.drop_left]

def read (x : Scene) (w : String) : Option Path :=
  if eligible x then
    realize.bind fun r =>
      (cut r w).bind fun t => (Bhuj.read x.onward t).map (path x r)
  else none

theorem reader (x : Scene) (p : Path) (w : String) :
    read x w = some p ↔ Derives x p w := by
  rw [← exact, read, run, (realize_iff _).mpr formed, Option.some_bind]
  split
  · change _ ↔ (p,w) ∈ (Bhuj.run x.onward).map (extend x standard)
    constructor
    · intro h
      obtain ⟨t,c,h⟩ := Option.bind_eq_some.mp h
      obtain ⟨cs,g,rfl⟩ := Option.map_eq_some.mp h
      rw [(cut_iff ..).mp c]
      exact List.mem_map.mpr ⟨(cs,t), (Bhuj.reader ..).mp g, rfl⟩
    · intro m
      obtain ⟨⟨cs,t⟩,g,e⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Option.bind_eq_some.mpr ⟨t, (cut_iff ..).mpr rfl,
        Option.map_eq_some.mpr ⟨cs,(Bhuj.reader ..).mpr g,rfl⟩⟩
  · simp

theorem unique {x : Scene} {p q : Path} {w : String}
    (h : Derives x p w) (g : Derives x q w) : p = q :=
  Option.some.inj (((reader ..).mpr h).symm.trans ((reader ..).mpr g))

/-! ## Worked readings and rejecting controls -/

def trip : Scene :=
  {onward := ⟨Bhuj.journey 4, []⟩, adadi := [entry], bather := 7, first := 0, last := 1}

def three : Scene :=
  {trip with onward := ⟨Bhuj.journey 4, [Bhuj.prior .drink 2 false, Bhuj.prior .eat 3 false]⟩}

theorem examples :
    grammar.outputs trip = ["snātvāvrajati"] ∧
    grammar.outputs three = ["snātvāpītvābhuktvāvrajati"] ∧
    Derives three ⟨standard,.water,[.gerund,.gerund]⟩ "snātvāpītvābhuktvāvrajati" ∧
    grammar.outputs {trip with context := [("yad",.other)], waiting := [5]} =
      ["snātvāvrajati"] ∧
    (grammar.outputs {trip with onward := Bhuj.exampleOf .eat true}).length = 5 := by
  refine ⟨rfl,rfl,(reader ..).mp rfl,rfl,?_⟩
  rw [number]
  rfl

theorem rejected :
    run {trip with bather := 8} = [] ∧
    run {trip with last := 4} = [] ∧
    run {trip with first := 2} = [] ∧
    run {trip with adadi := []} = [] ∧
    run {trip with adadi := [⟨"snā",[.c .ss,.c (.stop .retroflex .nasal),B008.oral .aa]⟩]} = [] ∧
    run {trip with context := [("pūrva",.actionOrder)]} = [] ∧
    run {trip with context := [("yad",.other)]} = [] ∧
    run {trip with onward := ⟨Bhuj.journey 4,[Bhuj.prior .drink 4 false]⟩} = [] ∧
    read trip "ṣṇātvāvrajati" = none ∧ read trip "snītvāvrajati" = none ∧
    read trip "snitvāvrajati" = none ∧ read trip "snātvīvrajati" = none ∧
    read trip "snātvāvrajataḥ" = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Bath
