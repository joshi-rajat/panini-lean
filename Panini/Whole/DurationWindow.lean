import Panini.Certified.Quantity
import Panini.Certified.LexicalChanges

/-!
# From the timed extent of an utterance to the pitch of one vowel

Check one continuous performance between actual rests. The plan marks each
vowel with its lexical tag and incoming accent, including dependent svaritas.
Each consonant occupies one position marked none. The separate clock record
has one entry per sound in half-mātrās. Its free text labels are immaterial.
We check proximity even across consonants and require the last planned sound
to be the sound of cessation. A shorter excerpt cannot double as a complete
call. We do not infer pauses from silence or repair a discontinuous plan.

Following the performance cases in Batch.B006 and Certified.Quantity, take
ordinary speech and sacrificial recitation here. The Subrahmaṇyā overrides
the ritual default. Keep both deliveries of ritual vauṣaṭ. Only a reading
with distinct accents feeds the local contact rules. A levelled unit and
one locally level position are different results. Study is treated separately
in Whole.AccentQuantity. Neither the lexical analysis nor pitch formation
preceding these operations is inferred here.

Kāśikā on 1.2.27–40 and 1.2.41, with the readings documented in
Certified.Quantity. For avasāna we follow the sound-at-rest interpretation
of Certified.Person (project numbering 1.4.109–110).
* https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.109.htm
-/

namespace Panini.Whole.DurationWindow

open Batch Certified
open B006 (Accent Nucleus Reading Surface)
open Quantity (Text Scene Recital)
abbrev Track := List B018.Segment

/-- The proposed endpoint is a zero-based sound index. -/
def uninterrupted (xs : Track) (last : Nat) : Bool :=
  Person.stopRun ⟨0,xs,last⟩ &&
    (List.range last).all (fun j => Person.closeRun ⟨0,xs,j⟩)

def Continuous (xs : Track) (last : Nat) : Prop :=
  xs.length = last + 1 ∧ ∀ j < last, ∃ pre : Track, ∃ a b tail,
    pre.length = j ∧ xs = pre ++ a :: b :: tail ∧ b.onset = a.onset + a.duration + 1

theorem uninterrupted_iff (xs : Track) (last : Nat) :
    uninterrupted xs last = true ↔ Continuous xs last := by
  simp only [uninterrupted,Bool.and_eq_true,Person.exactRest.iff_spec,Person.stopSpec,
    List.all_eq_true,List.mem_range,Person.exactContact.iff_spec,Person.closeSpec,Continuous]
  have scale (x y : Nat) : 2 * x = 2 * y + (2 * 0 + 2) ↔ x = y + 1 := by omega
  simp only [scale]

/-- The two exclusions from mandatory levelling in this fragment are
ordinary speech outside a distant address, and the three ritual exceptions. -/
def unchanged (t : Text) (s : Scene) : Bool :=
  match t,s with
  | .ordinary,.statement | .ordinary,.address false => true
  | .mantra k,.sacrifice => [B006.Rite.japa,.nyunkha,.saman].contains k
  | _,_ => false

def Retain (t : Text) (s : Scene) : Prop :=
  (t = .ordinary ∧ (s = .statement ∨ s = .address false)) ∨
  (s = .sacrifice ∧
    (t = .mantra .japa ∨ t = .mantra .nyunkha ∨ t = .mantra .saman))

theorem unchanged_iff (t : Text) (s : Scene) : unchanged t s = true ↔ Retain t s := by
  cases s <;> cases t <;> simp [unchanged,Retain]
  case address.ordinary d => cases d <;> simp [unchanged]

/-- Check the whole line, never a prefix ending at the distinguished vowel. -/
def offer (q : Recital) : Bool :=
  (q.text == .ordinary && Quantity.call q) ||
  (q.text != .subrahmanya && Quantity.sacrifice q) ||
  Quantity.cry q ||
  ((match q.scene with | .sacrifice => true | _ => false) && Quantity.formula q) ||
  (unchanged q.text q.scene && q.output == .distinct (q.line.map Prod.snd))

def Licensed (q : Recital) : Prop :=
  (q.text = .ordinary ∧ Quantity.farCall q) ∨
  (q.text ≠ .subrahmanya ∧ Quantity.ritual q) ∨
  Quantity.ritualCry q ∨
  (q.scene = .sacrifice ∧ Quantity.formulaSpec q) ∨
  (Retain q.text q.scene ∧ q.output = .distinct (q.line.map Prod.snd))

theorem offer_iff (q : Recital) : offer q = true ↔ Licensed q := by
  have scene : (match q.scene with | .sacrifice => true | _ => false) = true ↔
      q.scene = .sacrifice := by cases q.scene <;> simp
  simp only [offer,Licensed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Quantity.exactCall.iff_spec,Quantity.exactSacrifice.iff_spec,Quantity.exactCry.iff_spec,
    Quantity.exactFormula.iff_spec,scene,unchanged_iff,or_assoc]

structure Plan where
  text : Text
  scene : Scene
  before : List (Option Nucleus)
  focus : Nucleus
  after : List (Option Nucleus)

def Plan.line (p : Plan) :=
  p.before.filterMap id ++ p.focus :: p.after.filterMap id

def Plan.index (p : Plan) := (p.before.filterMap id).length

def Plan.last (p : Plan) := p.before.length + p.after.length

/-- The two possible distinct readings share a constructor, so we choose
the corresponding candidate by text before testing the licences. -/
def proposals (t : Text) (ns : List Nucleus) : List Reading :=
  [.level ns.length,.elevatedCry,
   .distinct (ns.map (if t == .subrahmanya then B006.formulaAccent else Prod.snd))]

def select (t : Text) (s : Scene) : List Nucleus → List Reading
  | [] => []
  | x :: xs => (proposals t (x :: xs)).filter (fun o => offer ⟨t,s,x,xs,o⟩)

def Admits (p : Plan) (o : Reading) :=
  ∃ x xs, p.line = x :: xs ∧ Licensed ⟨p.text,p.scene,x,xs,o⟩

private theorem proposed (q : Recital) (h : Licensed q) :
    q.output ∈ proposals q.text q.line := by
  have flat (k : Quantity.flat q) : q.output ∈ proposals q.text q.line := by
    obtain ⟨n,e,rfl⟩ := k
    simp [proposals,Recital.line,e]
  rcases h with ⟨_,_,f⟩ | ⟨_,_,_,f⟩ | ⟨_,_,f|e⟩ | ⟨_,f⟩ | ⟨r,e⟩
  · exact flat f
  · exact flat f
  · exact flat f
  · simp [proposals,e]
  · have hf := (Quantity.exactFormula.iff_spec q).mpr f
    simp [Quantity.formula,B006.readings] at hf
    simp [proposals,hf.1,hf.2]
  · have other : q.text ≠ .subrahmanya := by
      rcases r with ⟨h,_⟩ | ⟨_,h|h|h⟩ <;> simp [h]
    simp [proposals,other,e]

theorem select_iff (p : Plan) (o : Reading) :
    o ∈ select p.text p.scene p.line ↔ Admits p o := by
  unfold Admits
  cases p.line with
  | nil => simp [select]
  | cons x xs =>
    simp only [select,List.mem_filter,offer_iff,List.cons.injEq]
    constructor
    · exact fun h => ⟨x,xs,⟨rfl,rfl⟩,h.2⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
      exact ⟨proposed _ h,h⟩

/-! Only a distinct reading retains the contrast needed by the two
contextual rules. In particular, the pitch to the right of the focus
is the result of the ritual replacements, not an input flag. -/

inductive Result where
  | whole (count : Nat)
  | raised
  | localPitch (pitch : Surface)
  deriving DecidableEq, Repr

def realize (l : List Accent) (a : Accent) (r : List Accent) :=
  if Quantity.changedTo .sannatara ⟨l,a,r,.sannatara⟩ then Surface.sannatara
  else if Quantity.changedTo .level ⟨l,a,r,.level⟩ then .level
  else .keep a

def Local (l : List Accent) (a : Accent) (r : List Accent) (z : Surface) :=
  (a = .anudatta ∧ Quantity.peak r ∧ z = .sannatara) ∨
  (a = .anudatta ∧ Quantity.follows l ∧ ¬ Quantity.peak r ∧ z = .level) ∨
  ((a ≠ .anudatta ∨ (¬ Quantity.follows l ∧ ¬ Quantity.peak r)) ∧ z = .keep a)

theorem realize_iff (l : List Accent) (a : Accent) (r : List Accent) (z : Surface) :
    realize l a r = z ↔ Local l a r z := by
  rw [eq_comm]
  unfold realize
  split
  · next h =>
    obtain ⟨low,high,_⟩ := (Quantity.exactPre.iff_spec _).mp h
    change a = .anudatta at low
    simp [Local,low,high]
  · next h =>
    rw [Quantity.exactPre.iff_spec,Quantity.prePeak] at h
    split
    · next k =>
      obtain ⟨low,f,high,_⟩ := (Quantity.exactPost.iff_spec _).mp k
      change a = .anudatta at low
      simp [Local,low,f,high]
    · next k =>
      rw [Quantity.exactPost.iff_spec,Quantity.postSvarita] at k
      by_cases low : a = .anudatta
      · have high : ¬ Quantity.peak r := fun e => h ⟨low,e,rfl⟩
        have f : ¬ Quantity.follows l := fun e => k ⟨low,e,high,rfl⟩
        simp [Local,low,f,high]
      · simp [Local,low]

def hear (j : Nat) : Reading → Option Result
  | .level n => some (.whole n)
  | .elevatedCry => some .raised
  | .distinct ys =>
    match ys.drop j with
    | [] => none
    | a :: r => some (.localPitch (realize (ys.take j) a r))

def Heard (j : Nat) : Reading → Result → Prop
  | .level n, z => z = .whole n
  | .elevatedCry, z => z = .raised
  | .distinct ys, z => ∃ l a r b, ys = l ++ a :: r ∧ l.length = j ∧
      Local l a r b ∧ z = .localPitch b

theorem hear_iff (j : Nat) (o : Reading) (z : Result) :
    hear j o = some z ↔ Heard j o z := by
  cases o with
  | level | elevatedCry => simp [hear,Heard,eq_comm]
  | distinct ys =>
    constructor
    · intro h
      cases e : ys.drop j with
      | nil => simp [hear,e] at h
      | cons a r =>
        have hlen := congrArg List.length e
        simp at hlen
        refine ⟨ys.take j,a,r,realize (ys.take j) a r,?_,by rw [List.length_take]; omega,
          (realize_iff ..).mp rfl,?_⟩
        · rw [← e,List.take_append_drop]
        · simpa [hear,e,eq_comm] using h
    · rintro ⟨l,a,r,b,rfl,rfl,h,rfl⟩
      simp [hear,(realize_iff ..).mpr h]

def run (p : Plan) (xs : Track) : List Result :=
  if uninterrupted xs p.last then
    (select p.text p.scene p.line).filterMap (hear p.index)
  else []

def Performance (p : Plan) (xs : Track) (z : Result) :=
  Continuous xs p.last ∧ ∃ o, Admits p o ∧ Heard p.index o z

-- connects: Panini.Certified.Person | Panini.Certified.Quantity | performance_iff | Contact and the actual final sound determine the extent of the reading before the local pitch is resolved.
theorem performance_iff (p : Plan) (xs : Track) (z : Result) :
    z ∈ run p xs ↔ Performance p xs z := by
  by_cases ok : Continuous xs p.last <;>
    simp [run,uninterrupted_iff,ok,Performance,List.mem_filterMap,select_iff,hear_iff]

/-! A quantity prescription at the focus. The new quality is supplied
independently. 1.2.28 tests the *old* sound and 1.2.27 measures the new
one. The clock index counts consonants even though the pitch index does
not. No rule choosing the site or ordering a pluta is inferred here.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.28.htm
-/

structure Edit where
  order : Quantity.Prescription
  old : List Sound
  replacement : Sound

def fits (e : Edit) (xs : Track) (j : Nat) : Bool :=
  xs[j]?.toList.any fun b =>
    e.old.head?.toList.any fun oldVowel =>
      [B006.Quantity.hrasva,.dirgha,.pluta].any fun d =>
        Quantity.restrictSite ⟨e.order,e.old,(oldVowel,d)⟩ &&
        Quantity.measure ⟨[e.replacement],b.duration,d⟩

def Effective (e : Edit) (xs : Track) (j : Nat) :=
  Quantity.single e.old ∧ Quantity.vowel e.replacement ∧
    ∃ b d, xs[j]? = some b ∧ e.order = .named d ∧ b.duration = 2 * B006.matras d

theorem fits_iff (e : Edit) (xs : Track) (j : Nat) :
    fits e xs j = true ↔ Effective e xs j := by
  simp only [fits,Option.mem_toList,Option.mem_def,List.any_eq_true,Bool.and_eq_true,
    Quantity.exactTarget.iff_spec,Quantity.targetSpec,Quantity.exactMeasure.iff_spec,
    Quantity.measured,Effective]
  constructor
  · rintro ⟨b,h,oldVowel,_,d,_,⟨name,one,vowel⟩,⟨w,eq,hw⟩,dur⟩
    obtain rfl : e.replacement = w := (List.cons.inj eq).1
    exact ⟨⟨_,one,vowel⟩,hw,b,d,h,name,dur⟩
  · rintro ⟨⟨oldVowel,one,hv⟩,hw,b,d,h,name,dur⟩
    exact ⟨b,h,oldVowel,by simp [one],d,by cases d <;> decide,⟨name,one,hv⟩,⟨_,rfl,hw⟩,dur⟩

def retimed (e : Edit) (p : Plan) (xs : Track) :=
  if fits e xs p.before.length then run p xs else []

-- connects: Panini.Certified.Quantity | Panini.Certified.Person | retimed_iff | The duration realized at the old vowel's replacement is also used in the contact calculation for that same sound.
theorem retimed_iff (e : Edit) (p : Plan) (xs : Track) (z : Result) :
    z ∈ retimed e p xs ↔ Effective e xs p.before.length ∧ Performance p xs z := by
  by_cases h : Effective e xs p.before.length <;>
    simp [retimed,fits_iff,h,performance_iff]

/-! ## Which sound can end the plan after nominative su?

Take a vowel-final stem, in ordinary nonvocative speech. We check the
route on which the consonantal residue s has disappeared by 6.1.68.
At the exposed vowel we check the actual duration as well as the rest.
The lexical identity su and the stem's feminine derivation are given.
The arbitrary affix segments are already classified for it. A residue
with another audible sound cannot be sent through the unary loss rule.
This does not decide any later treatment of a retained s.

Kāśikā on the separate ṅī and āp cases of 6.1.68, as documented in
Certified.LexicalChanges. Only the final stem sound enters its loss site.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

structure Nominative where
  before : List (Option Nucleus)
  focus : Nucleus
  last : B126.Phone
  origin : B126.Feminine
  su : List B006.Segment

def Nominative.plan (n : Nominative) : Plan :=
  ⟨.ordinary,.statement,n.before,n.focus,[]⟩

def onlyS (ss : List B006.Segment) :=
  B006.aprkta (.affix ss) && (B006.residual ss).head? == some .s

def SolitaryS (ss : List B006.Segment) :=
  ∃ pre post, ss = pre ++ .audible .s :: post ∧ Quantity.silent pre ∧ Quantity.silent post

private theorem silent_nil {ss : List B006.Segment} (h : Quantity.silent ss) :
    B006.residual ss = [] := by
  induction ss with
  | nil => rfl
  | cons seg tail ih =>
    obtain ⟨_,rfl⟩ := h seg (by simp)
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem onlyS_iff (ss : List B006.Segment) : onlyS ss = true ↔ SolitaryS ss := by
  have first (pre post : List B006.Segment) (x : Sound) (h : Quantity.silent pre) :
      (B006.residual (pre ++ .audible x :: post)).head? = some x := by
    have empty := silent_nil h
    unfold B006.residual at empty ⊢
    simp [empty]
  rw [onlyS,Bool.and_eq_true,Quantity.exactAprkta.iff_spec,beq_iff_eq]
  constructor
  · rintro ⟨⟨pre,x,post,e,h,k⟩,head⟩
    cases B006.Form.affix.inj e
    rw [first pre post x h,Option.some.injEq] at head
    exact ⟨pre,post,by rw [head],h,k⟩
  · rintro ⟨pre,post,rfl,h,k⟩
    exact ⟨⟨pre,.s,post,rfl,h,k⟩,first _ _ _ h⟩

/-- Supply a singleton s only after establishing exactly this residue. -/
def exposed (n : Nominative) (xs : Track) : Bool :=
  onlyS n.su &&
    LexicalChanges.loss68 ⟨[],n.last,n.origin,.su,false,.p .s,[],[n.last]⟩ &&
    xs[n.before.length]?.toList.any fun b =>
      Quantity.measure ⟨[n.last.radical],b.duration,
        if n.last.long then .dirgha else .hrasva⟩

def Exposed (n : Nominative) (xs : Track) :=
  SolitaryS n.su ∧
  ((n.origin = .ngi ∧ n.last = .ii) ∨ (n.origin = .aap ∧ n.last = .aa)) ∧
  ∃ b, xs[n.before.length]? = some b ∧ b.duration = 4

private theorem vowel_not_hal (x : B126.Phone) (h : Quantity.single [x.radical]) :
    x.hal = false := by
  have excl : ∀ y : B126.Phone, Quantity.vowel y.radical → y.hal = false := by
    unfold Quantity.vowel
    intro y
    cases y with
    | p token => cases token <;> decide
    | _ => decide
  obtain ⟨_,e,hv⟩ := h
  exact excl x ((List.cons.inj e).1.symm ▸ hv)

theorem exposed_iff (n : Nominative) (xs : Track) :
    exposed n xs = true ↔ Exposed n xs := by
  have dental : (B126.Phone.p .s).hal = true := by decide
  simp only [exposed,Bool.and_eq_true,onlyS_iff,LexicalChanges.exactEnding.iff_spec,
    LexicalChanges.EndingLoss,Option.mem_toList,Option.mem_def,List.any_eq_true,
    Quantity.exactMeasure.iff_spec,Quantity.measured,Exposed,dental,reduceCtorEq,
    false_or,false_and,or_false,true_and,and_true,List.nil_append,and_assoc]
  constructor
  · rintro ⟨hs,h,b,atB,vow,dur⟩
    have noHal := vowel_not_hal n.last vow
    simp only [noHal,Bool.false_eq_true,false_or] at h
    refine ⟨hs,h,b,atB,?_⟩
    rcases h with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] at dur <;> exact dur
  · rintro ⟨hs,h,b,atB,dur⟩
    refine ⟨hs,Or.inr h,b,atB,?_,?_⟩
    · rcases h with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> exact ⟨_,rfl,by unfold Quantity.vowel; decide⟩
    · rcases h with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> exact dur

def atRest (n : Nominative) (xs : Track) :=
  if exposed n xs then run n.plan xs else []

-- connects: Panini.Certified.Quantity | Panini.Certified.LexicalChanges | atRest_iff | Analyzed indicators must leave exactly the solitary s consumed by the ending loss before the final feminine vowel can close the reading.
theorem atRest_iff (n : Nominative) (xs : Track) (z : Result) :
    z ∈ atRest n xs ↔ Exposed n xs ∧ Performance n.plan xs z := by
  by_cases h : Exposed n xs <;> simp [atRest,exposed_iff,h,performance_iff]

/-! ## Inverting a locally level output

The word tag exceptions can create lows in the formula, but no
post-svarita level can survive removal of *all* its svaritas. -/

private theorem distinct_iff (p : Plan) (ys : List Accent) :
    Admits p (.distinct ys) ↔
    (p.scene = .sacrifice ∧ p.text = .subrahmanya ∧ ys = p.line.map B006.formulaAccent) ∨
    (Retain p.text p.scene ∧ ys = p.line.map Prod.snd) := by
  unfold Admits
  cases e : p.line with
  | nil => simp [Plan.line] at e
  | cons x xs =>
    simp [Licensed,Quantity.farCall,Quantity.ritual,Quantity.ritualCry,Quantity.flat,
      ← Quantity.exactFormula.iff_spec,Quantity.formula,B006.readings,Recital.line,and_assoc]

private theorem level_map (p : Plan) (f : Nucleus → Accent) :
    Heard p.index (.distinct (p.line.map f)) (.localPitch .level) ↔
      f p.focus = .anudatta ∧ Quantity.follows ((p.before.filterMap id).map f) ∧
      ¬ Quantity.peak ((p.after.filterMap id).map f) := by
  rw [← hear_iff]
  have n : p.index = ((p.before.filterMap id).map f).length := by simp [Plan.index]
  simp only [n,Plan.line,List.map_append,List.map_cons,hear,List.drop_left,List.take_left,
    Option.some.injEq,Result.localPitch.injEq,realize_iff]
  simp [Local]

theorem local_level_iff (p : Plan) (xs : Track) :
    .localPitch .level ∈ run p xs ↔
      Continuous xs p.last ∧ Retain p.text p.scene ∧ p.focus.2 = .anudatta ∧
      Quantity.follows ((p.before.filterMap id).map Prod.snd) ∧
      ¬ Quantity.peak ((p.after.filterMap id).map Prod.snd) := by
  rw [performance_iff,Performance]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨o,accepted,h⟩
    cases o with
    | level | elevatedCry => contradiction
    | distinct ys =>
      rcases (distinct_iff ..).mp accepted with ⟨_,_,rfl⟩ | ⟨ok,rfl⟩
      · obtain ⟨_,⟨pre,n,eq⟩,_⟩ := (level_map ..).mp h
        have none := (B006.formulaOverride (p.before.filterMap id)).2.1
        simp [eq] at none
      · exact ⟨ok,(level_map ..).mp h⟩
  · rintro ⟨ok,h⟩
    exact ⟨_,(distinct_iff ..).mpr (Or.inr ⟨ok,rfl⟩),(level_map ..).mpr h⟩

-- connects: Panini.Certified.Person | Panini.Certified.LexicalChanges | final_level_iff | An apṛkta loss exposing a vowel at cessation rules out the following peak and leaves a precise criterion for a level tail.
theorem final_level_iff (n : Nominative) (xs : Track) :
    .localPitch .level ∈ atRest n xs ↔
      Exposed n xs ∧ Continuous xs n.before.length ∧ n.focus.2 = .anudatta ∧
        Quantity.follows ((n.before.filterMap id).map Prod.snd) := by
  rw [atRest_iff,← performance_iff,local_level_iff]
  simp [Nominative.plan,Plan.last,Retain,Quantity.peak]

/-! ## Controls

The ritual contrast uses the two vowels of vauṣaṭ from 1.2.35. The
remaining tests are structural, with synthetic times, supplied accents
and altered labels to isolate a single decision at a time. -/

private def cry : Plan :=
  ⟨.mantra .vausat,.sacrifice,[none,some (.other,.svarita),none],
    (.other,.anudatta),[none]⟩

private def five : Track :=
  [⟨"v",0,1⟩,⟨"au",2,4⟩,⟨"ṣ",7,1⟩,⟨"a",9,2⟩,⟨"ṭ",12,1⟩]

theorem ritual_choices :
    run cry five = [.whole 2,.raised] ∧
    run {cry with text := .mantra .ordinary} five = [.whole 2] ∧
    run {cry with text := .mantra .japa} five = [.localPitch .level] ∧
    run {cry with text := .subrahmanya} five = [.localPitch (.keep .anudatta)] := by
  decide

private def speech : Plan := {cry with text := .ordinary,scene := .address false}

theorem call_extent :
    run speech five = [.localPitch .level] ∧
    run {speech with scene := .address true} five = [.whole 2] ∧
    run {speech with scene := .address true,after := []} five = [] ∧
    run speech (five.take 4) = [] ∧
    run speech (five.take 4 ++ [⟨"ṭ",13,1⟩]) = [] := by decide

theorem timing_controls :
    retimed ⟨.named .hrasva,[.a],.a⟩ speech five = [.localPitch .level] ∧
    retimed ⟨.named .dirgha,[.a],.a⟩ speech five = [] ∧
    retimed ⟨.named .hrasva,[.t],.a⟩ speech five = [] ∧
    retimed ⟨.named .hrasva,[.a,.i],.a⟩ speech five = [] ∧
    retimed ⟨.literal .a,[.a],.a⟩ speech five = [] := by decide

private def three : Track := [⟨"a",0,2⟩,⟨"i",3,2⟩,⟨"u",6,2⟩]
private def peaks : Plan :=
  ⟨.ordinary,.statement,[some (.other,.svarita)],(.other,.anudatta),
    [some (.other,.svarita)]⟩

theorem overlap :
    run peaks three = [.localPitch .sannatara] ∧
    run {peaks with text := .subrahmanya,scene := .sacrifice} three =
      [.localPitch .sannatara] ∧
    run {peaks with
       text := .subrahmanya,scene := .sacrifice,after := [some (.deva,.svarita)]} three = [.localPitch (.keep .anudatta)] ∧
    run {peaks with
       text := .subrahmanya,scene := .sacrifice,focus := (.brahman,.svarita)} three = [.localPitch .sannatara] := by decide

private def feminine : Nominative :=
  ⟨speech.before,speech.focus,.ii,.ngi,[.audible .s,.indicator .u]⟩

private def four : Track := [⟨"n",0,1⟩,⟨"a",2,2⟩,⟨"d",5,1⟩,⟨"ī",7,4⟩]

theorem ending_controls :
    atRest feminine four = [.localPitch .level] ∧
    atRest {feminine with origin := .neither} four = [] ∧
    atRest {feminine with su := [.audible .s,.audible .u]} four = [] ∧
    atRest {feminine with su := [.indicator .s,.indicator .u]} four = [] ∧
    atRest feminine (four ++ [⟨"s",12,1⟩]) = [] := by decide

end Panini.Whole.DurationWindow
