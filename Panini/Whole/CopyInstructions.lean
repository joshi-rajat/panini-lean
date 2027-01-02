import Panini.Whole.Manner
import Panini.Whole.CopyStem
import Panini.Certified.ObservedLength
import Panini.Certified.RootReplacements
import Panini.Certified.RootDoubling
import Panini.Certified.Sandhi
import Panini.Certified.FirstMembers
import Panini.Certified.Tense

/-!
# Which root, and which occurrence, undergo the edit?

Follow the readings of the Kāśikā and Nyāsa documented in
`Certified.Reduplication`, `Certified.ObservedLength` and
`Certified.RootReplacements`, with the copy windows of B123.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

The first pass derives a basis for the **copied branch** of 6.1.8,
9 or 11. It accepts the specific environments of 18–21 and 29–32,
and the determinate perfect readings of cāy in 35. A Vedic decision
to omit copying is outside this branch. At 35 evidence identifies an
occurrence and may be inconclusive. The yaṅ reading of 21 has no
such evidence requirement. Input affixes and preverbs are nearest
first, at the level where the replacement is decided.

We track the root component of the prospective pair in 30–32.
Both projected copies must agree. We then supply the actual host
to CopyStem, including visible ya in an intensive and a separately
analyzed continuation for ṇi-san. That continuation begins at the
end of the selected root and includes any intervening sounds visible
for copying. At caṅ the effective root alone is visible, as in B123's
sup example. The branches with ṇi are projections on the selected
basis before independent grade or yuk changes. We use no yaṅ-luk,
copy loss, special copy grading, accent or final inflection.
An empty result means no instruction in the given family.
-/

namespace Panini.Whole.CopyInstructions

open Batch.B123 Certified Reduplication

structure Input where
  verb : Verb
  affixes : List Affix
  prefixes : List Prefix := []
  sense : Meaning := .other
  referent : Object := .other

def Input.atRoot (x : Input) (b : Block) : Context :=
  ⟨x.verb,x.affixes,x.prefixes,x.sense,x.referent,b⟩

def Input.pair (x : Input) (b : Block) : Prospective :=
  ⟨x.verb,x.affixes,b,b⟩

/-- Evidence is supplied for the perfect only. Its target has the
same affix and entry as the requested operation, with passage, token,
preverb analysis and ending description supplied by the reader. -/
structure Evidence where
  register : RootReplacements.Register := .ordinary
  passage : String := ""
  token : Nat := 0
  preverbs : List String := []
  description : String := ""
  records : List RootReplacements.Record := []

def Evidence.query (e : Evidence) (b : Block) : RootReplacements.Variation :=
  ⟨e.register,⟨e.passage,e.token,"cāy",e.preverbs,.lit,e.description⟩,
    RootReplacements.cay,e.records,b⟩

def preverb : String → Prefix
  | "pra" => .pra | "prati" => .prati | "abhi" => .abhi | "ava" => .ava
  | "āṅ" => .ang | "sam" => .sam | _ => .other

def alternatives (x : Input) (e : Evidence) (b : Block) :=
  let q := x.atRoot b
  let p := x.pair b
  sleepRun q || threeRun q || vashRun q || cayRun q || pyayPairRun q ||
    directRun p || niRun p || hveRun p ||
    (x.verb == .cay && x.prefixes == e.preverbs.reverse.map preverb && x.affixes.head? == some Affix.lit &&
      RootReplacements.variableKi (e.query b))

def Basis (x : Input) (e : Evidence) (b : Block) :=
  let q := x.atRoot b
  let p := x.pair b
  CausativeSleep q ∨ Three q ∨ VashUnchanged q ∨ Ki q ∨ Pi q ∨
    DirectShvi p ∨ CausativeShvi p ∨ CausativeHve p ∨
    (x.verb = .cay ∧ x.prefixes = e.preverbs.reverse.map preverb ∧ (∃ rest, x.affixes = .lit :: rest) ∧
      RootReplacements.VariableSpec (e.query b))

theorem alternatives_iff (x : Input) (e : Evidence) (b : Block) :
    alternatives x e b = true ↔ Basis x e b := by
  simp only [alternatives,Basis,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.head?_eq_some_iff,exactSleep.iff_spec,exactThree.iff_spec,exactVash.iff_spec,
    exactCay.iff_spec,exactPyayPair.iff_spec,exactShvi.iff_spec,exactShviNi.iff_spec,
    exactHveNi.iff_spec,RootReplacements.exactVariation.iff_spec,or_assoc,and_assoc]

private theorem same_block (b d : Block) (h : b.text = d.text) : b = d := by
  have inject (xs ys : List C) : consonants xs = consonants ys ↔ xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [consonants]
    | cons x xs ih => cases ys <;> simp [consonants] at * <;> exact fun _ => ih _
  rcases b with ⟨xs,v,cs⟩
  rcases d with ⟨ys,w,ds⟩
  simp only [Block.text,List.append_assoc,List.cons_append,List.nil_append] at h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [consonants] at h ⊢
           exact ⟨h.1,(inject _ _).mp h.2⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp [consonants] at h
    | cons other ys =>
      change Phone.con x :: _ = Phone.con other :: _ at h
      obtain ⟨hxy,ht⟩ := List.cons.inj h
      obtain rfl := Phone.con.inj hxy
      obtain ⟨rfl,rfl,rfl⟩ := Block.mk.inj (ih _ ht)
      rfl

def inventory := [supRoot,simRoot,viRoot,vash,RootReplacements.ki,RootReplacements.cay,
  piRoot,shvi,shu,hu]

private theorem covered (x : Input) (e : Evidence) (b : Block) (h : Basis x e b) :
    b ∈ inventory := by
  rcases h with hs|ht|hv|hk|hp|hd|hn|hh|hc
  · rw [show b = supRoot from hs.2.2]; decide
  · rcases ht.2 with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> change b = _ at h <;> subst b <;> decide
  · rw [same_block b vash hv.2.2]; decide
  · rw [same_block b RootReplacements.ki hk.2.2]; decide
  · rw [same_block b piRoot hp.2.2]; decide
  · rcases hd.2.2 with h|h <;> have he := congrArg Prod.fst h <;>
      change b = _ at he <;> subst b <;> decide
  · rcases hn.2.2 with h|h <;> have he := congrArg Prod.fst h <;>
      change b = _ at he <;> subst b <;> decide
  · rw [show b = hu from congrArg Prod.fst hh.2.2]; decide
  · rcases hc.2.2.2.2 with ⟨_,_,h⟩|⟨_,_,h⟩ <;> change b = _ at h <;> subst b <;> decide

def bases (x : Input) (e : Evidence) := inventory.filter (alternatives x e)

theorem bases_iff (x : Input) (e : Evidence) (b : Block) :
    b ∈ bases x e ↔ Basis x e b := by
  rw [bases,List.mem_filter,alternatives_iff]
  exact and_iff_right_of_imp (covered x e b)

/-! ### From the selected block to the copy window

On the intensive branch the regular length operation can now reach
the i of vi or the u of śu. A consonant-final sup, sim or vaś does
not expose a vowel at this boundary. Compare the timing for kū in
Whole.CopyChanges and the general proposal of Certified.RootDoubling.
-/

def stretched (b : Block) : Block := {b with vowel := lengthen b.vowel}

def longTrial (b : Block) : RootDoubling.Terminal :=
  ⟨CopyStem.render b.text,⟨.other,[.«ṅ»],[.p .y,.p .a]⟩,false,"yaṅ",
    CopyStem.render (stretched b).text⟩

def intensiveBase (b : Block) :=
  if b.coda.isEmpty && RootDoubling.yLength (longTrial b) then stretched b else b

theorem intensive_eq (b : Block) (h : b ∈ inventory) :
    intensiveBase b = if b.coda = [] then stretched b else b := by
  by_cases c : b.coda = []
  · have v : RootDoubling.LongForm (CopyStem.vowel b.vowel)
        (CopyStem.vowel (lengthen b.vowel)) := by
      simp only [inventory,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        unfold RootDoubling.LongForm <;> decide
    have hy : RootDoubling.yLength (longTrial b) = true := by
      apply (RootDoubling.exactY.iff_spec _).mpr
      refine ⟨⟨[.p .a],rfl⟩,by simp [longTrial],rfl,.inr (by simp [longTrial]),
        CopyStem.render (consonants b.onset),_,_,?_,v,?_⟩
      all_goals simp [longTrial,CopyStem.render,Block.text,stretched,c,CopyStem.transfer,consonants]
    simp [intensiveBase,c,hy]
  · simp [intensiveBase,c]

structure Continuation where
  next : Block
  more : Option (V × Text) := none

def withTail (b : Block) (s : Continuation) : Host :=
  .many b.onset b.vowel (b.coda ++ s.next.onset) s.next.vowel s.next.coda s.more

theorem tail_preserved (b : Block) (s : Continuation) :
    (withTail b s).text = b.text ++ s.next.text ++ trailing s.more := by
  simp [withTail,Host.text,Block.text,consonants,List.append_assoc]

def source (xs : List Affix) (s : Continuation) (b : Block) : CopyStem.Input :=
  match xs with
  | .lit :: _ => ({outside := .lit},.root 0 (.one b))
  | .yang :: _ => ({inside := .yang},.root 0 (withTail (intensiveBase b) ⟨⟨[.y],.a,[]⟩,none⟩))
  | .ni :: .cang :: _ => ({outside := .cang},.root 0 (.one b))
  | .ni :: .san :: _ => ({inside := .san},.root 0 (withTail b s))
  | _ => ({},.nonverbal b.text)

def WindowAt (xs : List Affix) (s : Continuation) (b : Block) (i : CopyStem.Input) :=
  (∃ t, xs = .lit :: t ∧ i = ({outside := .lit},.root 0 (.one b))) ∨
  (∃ t, xs = .yang :: t ∧
    i = ({inside := .yang},.root 0 (.two b.onset
      (if b.coda = [] then lengthen b.vowel else b.vowel) (b.coda ++ [.y]) .a []))) ∨
  (∃ t, xs = .ni :: .cang :: t ∧ i = ({outside := .cang},.root 0 (.one b))) ∨
  (∃ t, xs = .ni :: .san :: t ∧ i = ({inside := .san},.root 0 (withTail b s)))

theorem window_iff (xs : List Affix) (s : Continuation) (b : Block)
    (hb : b ∈ inventory) (i : CopyStem.Input) :
    WindowAt xs s b i ↔ i = source xs s b ∧ CopyStem.Domain i := by
  have ok (c : CopyStem.Context) (h : Host) :
      (i = (c,.root 0 h) ∧ CopyStem.Domain i) ↔
      i = (c,.root 0 h) ∧ CopyStem.Licensed c := by
    apply and_congr_right
    rintro rfl
    simp [CopyStem.Domain]
  have no : ¬(i = ({},.nonverbal b.text) ∧ CopyStem.Domain i) := by
    rintro ⟨rfl,hi⟩
    simp [CopyStem.Domain] at hi
  cases xs with
  | nil => simp [WindowAt,source,no]
  | cons k t =>
    cases k <;> simp [WindowAt,source,no,ok,CopyStem.Licensed,intensive_eq b hb]
    · cases t with
      | nil => simp [no]
      | cons next rest => cases next <;> simp [no,ok,CopyStem.Licensed]
    · by_cases c : b.coda = [] <;> simp [c,stretched,withTail,Host.two]

abbrev History := Block × CopyStem.Trace × Batch.B126.Form

def derive (x : Input) (e : Evidence) (s : Continuation) : List History :=
  (bases x e).flatMap fun b => (CopyStem.pipeline.run (source x.affixes s b)).map (b,·)

def Derivation (x : Input) (e : Evidence) (s : Continuation)
    (b : Block) (t : CopyStem.Trace) (w : Batch.B126.Form) :=
  Basis x e b ∧ ∃ i, WindowAt x.affixes s b i ∧ CopyStem.Derivation i t w

-- connects: Panini.Certified.Reduplication | Panini.Certified.RootReplacements | derive_iff | The perfect of cāy uses the determinate aligned reading while its intensive takes kī directly into the enlarged host.
-- connects: Panini.Certified.Reduplication | Panini.Certified.RootDoubling | derive_iff | Expose an open intensive root to length before including ya and reducing the first occurrence.
theorem derive_iff (x : Input) (e : Evidence) (s : Continuation)
    (b : Block) (t : CopyStem.Trace) (w : Batch.B126.Form) :
    (b,t,w) ∈ derive x e s ↔ Derivation x e s b t w := by
  simp only [derive,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    bases_iff,Derivation]
  constructor
  · rintro ⟨_,hb,⟨_,_⟩,hd,rfl,rfl,rfl⟩
    rw [CopyStem.sound_complete] at hd
    refine ⟨hb,_,(window_iff _ _ _ (covered _ _ _ hb) _).mpr ⟨rfl,?_⟩,hd⟩
    exact ⟨hd.1.1,by obtain ⟨n,h,k,_⟩ := hd.1.2.2; exact ⟨n,h,k⟩⟩
  · rintro ⟨hb,i,h,hd⟩
    obtain ⟨rfl,_⟩ := (window_iff _ _ _ (covered _ _ _ hb) _).mp h
    exact ⟨b,hb,(t,w),(CopyStem.sound_complete _ _ _).mpr hd,rfl,rfl⟩

private theorem launched (x : Input) (e : Evidence) (s : Continuation) (b : Block)
    (h : Basis x e b) : CopyStem.Domain (source x.affixes s b) := by
  have site : (∃ rest, x.affixes = .lit :: rest ∨ x.affixes = .yang :: rest) ∨
      BeforeSanCang x.affixes := by
    rcases h with hs|ht|hv|hk|hp|hd|hn|hh|hc
    · obtain ⟨t,he⟩ := hs.2.1
      exact .inr ⟨.cang,t,he,.inr rfl⟩
    · obtain ⟨t,he⟩ := ht.1
      exact .inl ⟨t,.inr he⟩
    · obtain ⟨t,he⟩ := hv.1
      exact .inl ⟨t,.inr he⟩
    · obtain ⟨t,he⟩ := hk.2.1
      exact .inl ⟨t,.inr he⟩
    · obtain ⟨_,t,he,rfl|rfl⟩ := hp.2.1
      · exact .inl ⟨t,.inl he⟩
      · exact .inl ⟨t,.inr he⟩
    · exact .inl hd.1
    · exact .inr hn.1
    · exact .inr hh.1
    · obtain ⟨t,he⟩ := hc.2.2.1
      exact .inl ⟨t,.inl he⟩
  rcases site with ⟨t,he|he⟩|⟨_,t,he,rfl|rfl⟩ <;>
    simp [he,source,CopyStem.Domain,CopyStem.Licensed]

/-- Erasing each history back to its selected basis recovers the full
ordered list, including both śvi possibilities where licensed. -/
theorem no_loss (x : Input) (e : Evidence) (s : Continuation) :
    (derive x e s).map Prod.fst = bases x e := by
  have one (b : Block) (h : b ∈ bases x e) :
      (((CopyStem.pipeline.run (source x.affixes s b)).map (b,·)).map Prod.fst) = [b] := by
    have accepted := launched x e s b ((bases_iff x e b).mp h)
    generalize source x.affixes s b = i at accepted ⊢
    rcases i with ⟨q,j⟩
    obtain ⟨hue,n,a,hj⟩ := accepted
    change j = .root n a at hj
    subst j
    rw [CopyStem.progress _ _ _ hue]
    rfl
  unfold derive
  generalize bases x e = bs at one ⊢
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_append,one b List.mem_cons_self,
      ih (fun z h => one z (List.mem_cons_of_mem _ h))]
    rfl

private def nextI : Continuation := ⟨⟨[],.i,[.ss]⟩,none⟩

private def early (x : Input) (e : Evidence := {}) :=
  (derive x e nextI).map (fun a => (a.1,a.2.1.2.1.raw.first,a.2.1.2.1.raw.second))

example :
    early ⟨.svap,[.ni,.cang],[],.other,.other⟩ = [(supRoot,supRoot,supRoot)] ∧
    early {verb := .hve,affixes := [.ni,.san]} = [(hu,hu,hu)] ∧
    early {verb := .shvi,affixes := [.ni,.cang]} = [(shvi,shvi,shvi),(shu,shu,shu)] ∧
    early {verb := .shvi,affixes := [.ni,.other,.cang]} = [] ∧
    early {verb := .vye,affixes := [.yang]} =
      [(viRoot,⟨[.v],.ii,[.y]⟩,⟨[.v],.ii,[.y]⟩)] ∧
    early {verb := .vash,affixes := [.yang]} =
      [(vash,⟨[.v],.a,[.sh,.y]⟩,⟨[.v],.a,[.sh,.y]⟩)] := by decide

private def hymn : Evidence :=
  {register := .vedic,passage := RootReplacements.verse.atWord.passage,token := 7,
    preverbs := ["ni"],description := "us",records := RootReplacements.corpus}

example :
    let x : Input := {verb := .cay,affixes := [.lit],prefixes := [.other]}
    let k := RootReplacements.ki
    early x hymn = [(k,k,k)] ∧ early x {hymn with token := 5} = [] ∧
    early {x with affixes := [.yang]} {} =
      [(k,⟨[.k],.ii,[.y]⟩,⟨[.k],.ii,[.y]⟩)] := by decide

/-! ### The observed length must belong to the reduced copy

Start with any single-trigger copied branch of CopyStem. Its reduction
is shared with the Vedic copied path. The caller identifies the lexical
entry and suffix, the outer flanks, any additional regular derivations,
and the collection of independently analyzed citations, as in
Certified.ObservedLength. Reconstruct the reduced copy in B123 and
prove it spells exactly the reduced interval of that derivation.
An earlier legal long realization defeats the special sanction.
The output enumerates the new sanctions alone.
-/

def short : V → V
  | .aa => .a | .ii | .e | .ai => .i | .uu | .o | .au => .u | .rrv => .rv
  | v => v

def restored (p : CopyStem.Pair) : Block :=
  let a := p.raw.first
  let skip := CopyStem.prefer p.why (CopyStem.brief a)
  ⟨(if skip then a.onset.drop 1 else a.onset).take 1,short a.vowel,[]⟩

private theorem no_vowels (cs : List C) :
    (CopyStem.render (consonants cs)).filter Batch.B126.Phone.vowel = [] := by
  induction cs with
  | nil => rfl
  | cons initial tail ih =>
    have hc : (CopyStem.transfer (.con initial)).vowel = false := by cases initial <;> decide
    change (CopyStem.transfer (.con initial) :: CopyStem.render (consonants tail)).filter _ = []
    simp [List.filter_cons,hc,ih]

private theorem exposed (p : CopyStem.Pair) :
    CopyStem.render (restored p).text =
      CopyStem.reduce p.why (CopyStem.brief p.raw.first) := by
  let a := p.raw.first
  have hv : (CopyStem.shortVowel a.vowel).vowel = true := by
    cases a.vowel <;> decide
  have hs : CopyStem.transfer (.vow (short a.vowel)) = CopyStem.shortVowel a.vowel := by
    cases a.vowel <;> rfl
  have keep : CopyStem.prefer p.why (CopyStem.brief a) = true → 2 ≤ a.onset.length := by
    intro h
    obtain ⟨_,_,x,y,xs,ys,he,hm,_⟩ := (CopyStem.prefer_iff _ _).mp h
    have h₁ : (CopyStem.shortVowel a.vowel).radical ∉
        [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s] := by
      cases a.vowel <;> decide
    have h₂ : (CopyStem.shortVowel a.vowel).radical ∉
        [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p] := by cases a.vowel <;> decide
    change CopyStem.brief a = _ at he
    match e : a.onset with
    | [] =>
      simp [CopyStem.brief,e,CopyStem.render,consonants] at he
      exact (h₁ (he.1.symm ▸ hm.1)).elim
    | [_] =>
      simp [CopyStem.brief,e,CopyStem.render,consonants] at he
      exact (h₂ (he.2.1.symm ▸ hm.2)).elim
    | _ :: _ :: _ => simp
  have hc (sym : C) : (CopyStem.transfer (.con sym)).vowel = false := by cases sym <;> decide
  have n (l : List C) : CopyStem.render (consonants l) =
      l.map (fun sym => CopyStem.transfer (.con sym)) := by simp [CopyStem.render,consonants]
  have htail (l : List C) :
      (l.map (fun sym => CopyStem.transfer (.con sym))).filter Batch.B126.Phone.vowel = [] :=
    n l ▸ no_vowels l
  change CopyStem.render (Block.mk
    ((if CopyStem.prefer p.why (CopyStem.brief a) then a.onset.drop 1 else a.onset).take 1)
    (short a.vowel) []).text = CopyStem.reduce p.why (CopyStem.brief a)
  unfold CopyStem.reduce
  cases hp : CopyStem.prefer p.why (CopyStem.brief a) <;>
    match e : a.onset with
    | [] | [_] | _ :: _ :: _ =>
      first
      | solve | have bad := keep hp; simp [e] at bad
      | simp [CopyStem.brief,CopyStem.normal,CopyStem.special,e,Block.text,consonants,
          CopyStem.render,List.filter_cons,hv,hs,hc,Function.comp_def,htail]

/-- CopyStem supplies the copied branch in ordinary speech. Its very
same raw pair is a licensed choice in either register, even where a
Vedic permission to omit copying also applies. -/
def registered (i : CopyStem.Input) (v : Bool) (d : Copies) :=
  let q : Doubling := ⟨i.2,i.1.entry,i.1.outside,i.1.inside,v,.copied d⟩
  perform sanYangSite q || perform litSite q || perform shluSite q || perform cangSite q

theorem registered_copy (i : CopyStem.Input) (v : Bool) (t : CopyStem.Trace)
    (u : Batch.B126.Form) (hd : CopyStem.Derivation i t u) :
    registered i v t.2.1.raw = true := by
  let q : Doubling := ⟨i.2,i.1.entry,i.1.outside,i.1.inside,v,.copied t.2.1.raw⟩
  obtain ⟨⟨hl,_,n,h,hs,ht,_⟩,_⟩ := hd
  have hr : Regular q := ⟨n,h,hs,.inl ⟨_,rfl,ht⟩⟩
  simp only [registered,Bool.or_eq_true,exactSanYang.iff_spec,exactLit.iff_spec,
    exactShlu.iff_spec,exactCang.iff_spec,or_assoc]
  rcases hl with ⟨_,a⟩|⟨_,a|a|a⟩
  · exact .inl ⟨a,hr⟩
  · exact .inr (.inl ⟨a,hr⟩)
  · exact .inr (.inr (.inl ⟨a,hr⟩))
  · exact .inr (.inr (.inr ⟨a,hr⟩))

structure Witness where
  source : CopyStem.Input
  root : String
  suffix : String
  vedic : Bool
  left : Text := []
  right : Text := []
  additional : List Text := []
  citations : List ObservedLength.Citation

def observation (x : Witness) (p : CopyStem.Pair) (w : Text) : ObservedLength.Query :=
  let l := x.left ++ p.raw.pre
  let r := p.raw.second.text ++ p.raw.post ++ x.right
  let b := restored p
  ⟨x.vedic,x.root,x.suffix,l,b,r,x.citations,(l ++ b.text ++ r) :: x.additional,w⟩

def observed (x : Witness) : List Text :=
  (CopyStem.pipeline.run x.source).flatMap fun z =>
    let p := z.1.2.1
    (x.citations.map (·.sounds)).filter fun w => ObservedLength.sanction (observation x p w)

def Attested (x : Witness) (w : Text) :=
  ∃ t u, CopyStem.Derivation x.source t u ∧
    registered x.source x.vedic t.2.1.raw = true ∧
    CopyStem.render (restored t.2.1).text = t.2.2.2 ∧
    ObservedLength.Stated (observation x t.2.1 w)

-- connects: Panini.Whole.CopyStem | Panini.Certified.ObservedLength | observed_iff | Reconstruct the reduced copy under the ordinary or khay rule, then require a Vedic citation with the entire untouched second occurrence.
theorem observed_iff (x : Witness) (w : Text) : w ∈ observed x ↔ Attested x w := by
  simp only [observed,List.mem_flatMap,List.mem_filter,List.mem_map,ObservedLength.exactTuj.iff_spec]
  constructor
  · rintro ⟨⟨t,u⟩,h,_,a⟩
    have d := (CopyStem.sound_complete _ _ _).mp h
    refine ⟨t,u,d,registered_copy _ _ _ _ d,?_,a⟩
    have hs := (CopyStem.short_spec _ _).mp d.2.1
    have red := (CopyStem.reduce_iff _ _ _ hs.1
      (hs.2.symm ▸ CopyStem.has_nucleus _)).mp d.2.2.1
    rw [exposed,red,hs.2]
  · rintro ⟨t,u,d,_,_,a⟩
    obtain ⟨r,hr,_,_,hw⟩ := a.2.2.2
    exact ⟨(t,u),(CopyStem.sound_complete _ _ _).mpr d,⟨r,hr,hw⟩,a⟩

private def tujExample : Witness :=
  {source := ({outside := .lit},.root 0 (.one tuj)),root := "tuj",suffix := "kānac",
   right := [.vow .aa,.con .n,.vow .a],vedic := true,
   citations := ObservedLength.exampleTuj.tradition}

example :
    observed tujExample = [ObservedLength.longForm] ∧
    observed {tujExample with additional := [ObservedLength.longForm]} = [] ∧
    observed {tujExample with suffix := "ṇal"} = [] ∧
    observed {tujExample with source := ({outside := .lit},.copied (double (.one tuj)))} = [] :=
  by decide

/-! ### Ṣyaṅ inside the first member

Use the consonant + yā configuration of B123. Preserve the earlier
member, even if it has further glides. 6.1.108 sees the internal
contact at vocalization. If it absorbs ā, the new i at the edge of
the member can undergo 6.3.139 at the compound junction. On the
Vedic nonabsorption branch that i is internal. We stop at this step.
See the Kāśikā readings in Certified.Sandhi and Certified.FirstMembers.
-/

def display (w : Text) := Manner.iast (CopyStem.render w)

structure CompoundSite where
  kind : Compound
  origin : Formation
  before : Text
  last : C
  glide : C := .y
  next : Text
  vedic : Bool := false
  connected : Bool := true

def CompoundSite.front (x : CompoundSite) := x.before ++ [.con x.last]

def atSyang (x : CompoundSite) : PairSite :=
  ⟨x.kind,x.origin,x.front,x.glide,[.vow .aa],x.next,x.front ++ [.vow .i,.vow .aa]⟩

def changes (x : CompoundSite) :=
  affixEdit .tatpurusha [putra,pati] (atSyang x) ||
    affixEdit .bahuvrihi [bandhu] (atSyang x)

def Changes (x : CompoundSite) :=
  ((x.kind = .tatpurusha ∧ (x.next = putra ∨ x.next = pati)) ∨
    (x.kind = .bahuvrihi ∧ x.next = bandhu)) ∧ x.origin = .mainSyang ∧ x.glide = .y

theorem changes_iff (x : CompoundSite) : changes x = true ↔ Changes x := by
  simp [changes,exactKin.iff_spec,exactBandhu.iff_spec,Kin,Bandhu,Syang,
    atSyang,Changes,or_and_right,and_assoc]

def meet (x : CompoundSite) (keep : Bool) : Sandhi.Samprasarana :=
  ⟨⟨Sandhi.basic .i,Sandhi.aa,true,
     if keep then [Sandhi.basic .i,Sandhi.aa] else [Sandhi.basic .i]⟩,
   some (CopyStem.consSound x.glide),.atVocalization,x.vedic⟩

def exposedI (x : CompoundSite) : FirstMembers.Stretch :=
  let f := CopyStem.render x.front
  ⟨{front := f,key := display (x.front ++ [.con x.glide,.vow .aa]),
    last := .p .i,following := .member (display x.next),
    connected := x.connected,samprasaranaOf := some (CopyStem.consSound x.glide)},
    f ++ [.ii]⟩

def endVowel (x : CompoundSite) :=
  if FirstMembers.lengthen FirstMembers.replacement (exposedI x) then V.ii else V.i

theorem endVowel_iff (x : CompoundSite) (h : x.glide = .y) :
    endVowel x = if x.connected then .ii else .i := by
  have ok : FirstMembers.Replacement (exposedI x) ↔ x.connected = true := by
    constructor
    · exact fun a => a.1.1
    · intro a
      refine ⟨⟨a,.ii,rfl,.inr (.inl ⟨.inl rfl,rfl⟩)⟩,⟨_,rfl⟩,.inl ⟨?_,rfl⟩⟩
      simp [exposedI,h,CopyStem.consSound]
  simp only [endVowel,FirstMembers.exactReplacement.iff_spec,ok]

def compounds (x : CompoundSite) : List Text :=
  if changes x then
    (if Sandhi.vocalized (meet x false) then [x.front ++ [.vow (endVowel x)] ++ x.next] else []) ++
    (if Sandhi.vocalized (meet x true) then [(atSyang x).editedLeft ++ x.next] else [])
  else []

def CompoundResult (x : CompoundSite) (w : Text) :=
  Changes x ∧
    (w = x.front ++ [.vow (if x.connected then .ii else .i)] ++ x.next ∨
     (x.vedic = true ∧ w = x.front ++ [.vow .i,.vow .aa] ++ x.next))

-- connects: Panini.Certified.Reduplication | Panini.Certified.Sandhi | compounds_iff | Only an eligible principal ṣyaṅ creates the i and ā contact in the first member.
-- connects: Panini.Certified.Sandhi | Panini.Certified.FirstMembers | compounds_iff | Coalescence brings i to the end of the member where length can apply, while preserving ā keeps i internal.
theorem compounds_iff (x : CompoundSite) (w : Text) :
    w ∈ compounds x ↔ CompoundResult x w := by
  by_cases h : Changes x
  · have contact (k : Bool) : Sandhi.vocalized (meet x k) = true ↔
        k = false ∨ x.vedic = true := by
      have a : Sandhi.Ac Sandhi.aa := .inr (.inl (by decide))
      have g : Sandhi.WasGlide (meet x k) := .inl ⟨by simp [meet,h.2.2,CopyStem.consSound],rfl⟩
      rw [Sandhi.exactVocalized.iff_spec,Sandhi.Vocalized]
      simp only [g,true_and]
      cases k <;> simp [Sandhi.Previous,meet,a]
    simp [compounds,changes_iff,h,CompoundResult,contact,endVowel_iff x h.2.2,atSyang,
      List.mem_ite_nil_right]
  · simp [compounds,changes_iff,h,CompoundResult]

private def sampleCompound : CompoundSite :=
  {kind := .tatpurusha, origin := .mainSyang,
    before := [.con .k,.vow .aa,.con .r,.vow .ii,.con .ss,.vow .a,
      .con .g,.vow .a,.con .n],last := .dh,next := putra}

example :
    (compounds sampleCompound).map display = ["kārīṣagandhīputra"] ∧
    (compounds {sampleCompound with kind := .bahuvrihi,next := bandhu}).map display =
      ["kārīṣagandhībandhu"] ∧
    compounds {sampleCompound with next := putra ++ pati} = [] ∧
    compounds {sampleCompound with origin := .subordinateSyang} = [] := by decide

/-! ### Participial uses of the root instructions

The noncopying niṣṭhā counterpart of pyāy is sensitive to prefix and
referent. Here the temporal input licenses the prospective suffixes
(3.2.102, before role selection). The selected suffix is attached after
the specified number of intervening ṇi affixes. Evaluate the positive
instructions of 22–28 at that boundary. Testing the possible blocks
once each preserves both alternatives of 26 without duplicating the
śi already licensed by 24 or 25. For the lexicalized śṛta of 27 the
suffix is already present. Keep that reading distinct from śrīñ in
cooking at 36, where we take only the participial applications and
the distributional reading of the Soma citation in RootReplacements.

Output is the local intermediate with the affix exponent, before
subsequent lengthening, changes to the niṣṭhā dental and inflection.
The only prefix included is the one built into the āśīr stipulation.
As in the copying pass, an empty result leaves other rules open.
-/

inductive Ending where
  | kta | ktavatu
  deriving DecidableEq

def Ending.sign : Ending → Tense.Sign
  | .kta => .kta | .ktavatu => .ktavatu

def Ending.affix : Ending → Affix
  | .kta => .kta | .ktavatu => .ktavat

def Ending.text : Ending → String
  | .kta => "ta" | .ktavatu => "tavat"

inductive EntryAtRoot where
  | general (v : Verb)
  | shriCook
  deriving DecidableEq

def EntryAtRoot.verb : EntryAtRoot → Verb
  | .general v => v
  | .shriCook => .other

inductive Referent where
  | named (o : Object)
  | soma
  deriving DecidableEq

def Referent.object : Referent → Object
  | .named obj => obj
  | .soma => .other

structure Event where
  time : Tense.Calendar
  entry : EntryAtRoot
  causatives : Nat := 0
  before : List String := []
  sense : Meaning := .other
  object : Referent := .named .other
  vedic : Bool := false
  number : Fin 3 := 0

def eventInput (x : Event) (k : Ending) : Input :=
  ⟨x.entry.verb,List.replicate x.causatives .ni ++ [k.affix],
    x.before.map preverb,x.sense,x.object.object⟩

def issue (x : Event) : List Ending :=
  [Ending.kta,.ktavatu].filter fun k =>
    Tense.nistha {time := x.time,result := .give k.sign}

theorem issue_iff (x : Event) (k : Ending) : k ∈ issue x ↔ Tense.Past x.time := by
  cases k <;> simp [issue,Tense.exactNistha.iff_spec,Tense.NisthaLaw,Ending.sign]

def participial (x : Input) (b : Block) :=
  let q := x.atRoot b
  sphayRun q || styaRun q || senseRun q || pratiRun q || optionalRun q || pyayPartRun q

def Participial (x : Input) (b : Block) :=
  let q := x.atRoot b
  Sphi q ∨ Stya q ∨ BySense q ∨ ByPrati q ∨ ByOption q ∨ Pina q

def sphi : Block := ⟨[.s,.ph],.ii,[]⟩
def sti : Block := ⟨[.s,.t],.i,[]⟩
def partInventory := [sphi,sti,shi,shya,piRoot]

theorem part_iff (x : Input) (b : Block) :
    b ∈ partInventory.filter (participial x) ↔ Participial x b := by
  have h : participial x b = true ↔ Participial x b := by
    simp only [participial,Participial,Bool.or_eq_true,exactSphay.iff_spec,exactStya.iff_spec,
      exactSense.iff_spec,exactPrati.iff_spec,exactAbhiAva.iff_spec,exactPyayPart.iff_spec,
      or_assoc]
  rw [List.mem_filter,h]
  apply and_iff_right_of_imp
  rintro (hs|ht|hm|hp|ho|hi)
  · rw [same_block b sphi hs.2.2]; decide
  · rw [show b = sti from ht.2.2.2]; decide
  · rw [show b = shi from hm.2.2]; decide
  · rw [show b = shi from hp.2.2]; decide
  · rcases ho.2.2 with h|h <;> change b = _ at h <;> subst b <;> decide
  · rw [same_block b piRoot hi.2.2.2]; decide

def milkSite (x : Input) : Cooking :=
  ⟨x.verb,x.affixes,x.sense,x.referent,
   (vocalise ⟨[.sh,.r],.aa,[]⟩).text ++ [.con .t,.vow .a]⟩

def milkForms (x : Input) :=
  if cooked (milkSite x) then [display (milkSite x).result] else []

theorem milk_iff (x : Input) (w : String) :
    w ∈ milkForms x ↔ Shrita (milkSite x) ∧ w = "śṛta" := by
  have e : display (milkSite x).result = "śṛta" := rfl
  simp [milkForms,List.mem_ite_nil_right,exactCooked.iff_spec,e]

def vedicSite (x : Event) (k : Ending) (w : String) : RootReplacements.VedicSite :=
  {root := if x.entry = .shriCook then .shriCook else .other,
   slot := if x.causatives = 0 then (if k = .kta then .kta else .ktavatu) else .other,
   register := if x.vedic then .vedic else .ordinary,nearest := x.before.head?,
   soma := x.object == .soma,number := x.number,out := w}

def exceptional (x : Event) (k : Ending) :=
  if x.vedic then (RootReplacements.prescribed (vedicSite x k "")).toList else []

theorem exceptional_iff (x : Event) (k : Ending) (w : String) :
    w ∈ exceptional x k ↔
      x.vedic = true ∧ x.entry = .shriCook ∧ RootReplacements.CookingLaw (vedicSite x k w) := by
  have e : RootReplacements.prescribed (vedicSite x k w) =
      RootReplacements.prescribed (vedicSite x k "") := rfl
  have h : w ∈ exceptional x k ↔ RootReplacements.irregular (vedicSite x k w) = true := by
    have hv : (vedicSite x k w).register = .vedic ↔ x.vedic = true := by
      cases a : x.vedic <;> simp [vedicSite,a]
    simp only [exceptional,List.mem_ite_nil_right,Option.mem_toList,RootReplacements.irregular,
      Bool.and_eq_true,beq_iff_eq,hv,e]
    rfl
  rw [h,RootReplacements.exactIrregular.iff_spec,RootReplacements.IrregularLaw]
  by_cases a : x.entry = .shriCook <;> cases v : x.vedic <;>
    simp [vedicSite,a,v]

def parts (x : Event) (k : Ending) : List String :=
  let i := eventInput x k
  ((partInventory.filter (participial i)).map fun b => display b.text ++ k.text) ++
    (milkForms i ++ exceptional x k)

def participles (x : Event) :=
  (issue x).flatMap fun k => (parts x k).map (k,·)

def Result (x : Event) (k : Ending) (w : String) :=
  Tense.Past x.time ∧
    ((∃ b, Participial (eventInput x k) b ∧ w = display b.text ++ k.text) ∨
     (Shrita (milkSite (eventInput x k)) ∧ w = "śṛta") ∨
     (x.vedic = true ∧ x.entry = .shriCook ∧ RootReplacements.CookingLaw (vedicSite x k w)))

-- connects: Panini.Certified.Tense | Panini.Certified.Reduplication | participles_iff | The chosen past suffix and any intervening ṇi determine the environment for vocalization and the scope of the śyai option.
-- connects: Panini.Certified.Tense | Panini.Certified.RootReplacements | participles_iff | Pass the chosen participial slot to the Vedic śrīñ instruction with the actual number, referent and nearest prefix.
theorem participles_iff (x : Event) (k : Ending) (w : String) :
    (k,w) ∈ participles x ↔ Result x k w := by
  have hs : (k,w) ∈ participles x ↔ Tense.Past x.time ∧ w ∈ parts x k := by
    simp only [participles,List.mem_flatMap,List.mem_map,Prod.mk.injEq,issue_iff]
    constructor
    · rintro ⟨_,h,_,hm,rfl,rfl⟩
      exact ⟨h,hm⟩
    · rintro ⟨h,hm⟩
      exact ⟨k,h,w,hm,rfl,rfl⟩
  rw [hs]
  simp only [parts,Result,List.mem_append,List.mem_map,part_iff,milk_iff,exceptional_iff,
    eq_comm (a := w)]

private def past : Tense.Calendar := ⟨40,30,20,⟨35,some 2⟩,[]⟩

private def solid : Event :=
  {time := past,entry := .general .shyai,sense := .solidification}

private def milk : Event :=
  {time := past,entry := .general .shra,sense := .cooking,object := .named .milk}

private def soma : Event :=
  {time := past,entry := .shriCook,vedic := true,object := .soma,number := 2}

example :
    participles {solid with before := ["sam","abhi"]} =
      [(.kta,"śita"),(.kta,"śyāta"),(.ktavatu,"śitavat"),(.ktavatu,"śyātavat")] ∧
    participles {solid with before := ["prati"],sense := .other} =
      [(.kta,"śita"),(.ktavatu,"śitavat")] ∧
    participles {solid with before := ["sam","prati"],sense := .other} = [] ∧
    participles {solid with time := {past with more := [⟨32,none⟩]}} = [] := by decide

example :
    participles milk = [(.kta,"śṛta")] ∧
    participles {milk with causatives := 1} = [(.kta,"śṛta")] ∧
    participles {milk with causatives := 2} = [] ∧
    participles soma = [(.kta,"śrāta"),(.ktavatu,"śrātavat")] ∧
    participles {soma with number := 0} = [(.kta,"śrita"),(.ktavatu,"śritavat")] ∧
    participles {soma with before := ["āṅ"]} = [(.kta,"āśīrta"),(.ktavatu,"āśīrtavat")] :=
  by decide

example :
    let site : Event := {time := past,entry := .general .pyay,before := ["āṅ"]}
    participles site = [] ∧
    participles {site with object := .named .udder} = [(.kta,"pīta"),(.ktavatu,"pītavat")] ∧
    early {verb := .pyay,affixes := [.lit],prefixes := [.ang]} = [(piRoot,piRoot,piRoot)] :=
  by decide

end Panini.Whole.CopyInstructions
