import Panini.Whole.Pass
import Panini.Certified.Declension
import Panini.Certified.PronounChanges
import Panini.Certified.StemElisions
import Panini.Certified.Sandhi
import Panini.Certified.WordEndings
import Panini.Certified.Sibilants
import Panini.Certified.ConsonantChoice

/-!
# Direct neuters at a stop-initial word boundary

The input supplies a live external suP, a non-address reading, grammatical
gender, and the following onset in saṃhitā. The seven short-a analyses of
B161 and ordinary short i/u stems are singular. For the latter the caller
supplies the unchanged part of the stem. Independent numeral aṣṭan is
plural. Both of its results start with the same input. No compound-internal
luk, other declensions, counts inferred from meanings, or accent here.

Kāśikā on aṣṭan, including the order of the optional change and auś,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.84.htm
On dadhi and madhu, the whole am substitute even for su, the ḍ marker
preventing vowel merger, and the two prohibitions see Kāśikā, Nyāsa and
Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.26.htm
We follow the pūrvarūpa reading of am, also selecting the contracted
branch in Vedic usage. Marker stripping is supplied for adḍ and auś.
At the next boundary we stop after the m and d decisions, before optional
homorganic nasal substitution or further recitational choices. See
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Whole.NeuterEnd

open Batch Certified
open B161 (Case Count Register AStem)
open Declension (Gender Head)

inductive Word where
  | a (b : AStem)
  | i (trunk : String)
  | u (trunk : String)
  | eight
  deriving DecidableEq

def head : Word → Head
  | .a .katara => .datara "kim"
  | .a .katama => .datama "kim"
  | .a .ekatara => .datara "eka"
  | .a b => .lexical (b.trunk ++ "a")
  | .i p => .lexical (p ++ "i")
  | .u p => .lexical (p ++ "u")
  | .eight => .lexical "aṣṭan"

inductive Stop where
  | k | t | p | g | d | b
  deriving DecidableEq

def onset : Stop → Sound
  | .k => .k | .t => .t | .p => .p
  | .g => .g | .d => .d | .b => .b

structure Input where
  word : Word
  c : Case
  n : Count
  next : Stop
  g : Gender := .neuter
  mode : Register := .ordinary

def Direct (x : Input) := x.c = .nom ∨ x.c = .acc

def Domain (x : Input) :=
  Direct x ∧ x.g = .neuter ∧
    ((x.word ≠ .eight ∧ x.n = .sg) ∨ (x.word = .eight ∧ x.n = .pl))

/-- The ā branch first has two vowels, which coalesce before 7.1.21. -/
def rawEight (long : Bool) :=
  if long then "aṣṭan".toList.dropLast ++ ['ā'] else "aṣṭan".toList

def stem (long : Bool) : Word → List Char
  | .a b => b.trunk.toList ++ ['a']
  | .i p => p.toList ++ ['i']
  | .u p => p.toList ++ ['u']
  | .eight =>
    let raw := rawEight long
    if raw.getLast? == some 'ā' then raw.dropLast.dropLast ++ ['ā'] else raw

def singular (x : Input) : Declension.Singular :=
  ⟨stem false x.word,head x.word,x.g,x.mode⟩

def numberSite (x : Input) : PronounChanges.Boundary :=
  match B161.source x.c x.n with
  | .jas => ⟨.sup .nom .pl,[.a,.s],false⟩
  | .shas => ⟨.sup .acc .pl,[.a,.s],false⟩
  | _ => ⟨.suffix,[],false⟩

def prepared (x : Input) (long : Bool) :=
  PronounChanges.eight ⟨[],⟨.eight,.neuter,.neuter⟩,numberSite x,rawEight long⟩ &&
    ((rawEight long).getLast? != some 'ā' ||
      Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩)

private theorem preparation (x : Input) (long : Bool) (d : Direct x) (n : x.n = .pl) :
    prepared x long = true := by
  have e : PronounChanges.Vibhakti (numberSite x).kind := by
    rcases d with h | h
    · exact Or.inl ⟨.nom,.pl,by simp [numberSite,h,n,B161.source]⟩
    · exact Or.inl ⟨.acc,.pl,by simp [numberSite,h,n,B161.source]⟩
  rw [prepared,Bool.and_eq_true,PronounChanges.exactEight.iff_spec]
  refine ⟨⟨rfl,e,?_⟩,?_⟩
  · cases long
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Bool.or_eq_true]
    right
    apply (Sandhi.exactHomogeneous.iff_spec _).mpr
    exact ⟨rfl,Sandhi.aa,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩

inductive Suffix where
  | zero | am | add | aush
  deriving DecidableEq

def citation : Suffix → B160.Ending
  | .zero => .luk
  | .am => .replace "am"
  | .add => .replace "adḍ"
  | .aush => .replace "auś"

inductive Choice where
  | silent | regular | protectedAm | marked | retainedN | lengthened
  deriving DecidableEq

def choices : List Choice :=
  [.silent,.regular,.protectedAm,.marked,.retainedN,.lengthened]

def suffix : Choice → Suffix
  | .silent | .retainedN => .zero
  | .regular | .protectedAm => .am
  | .marked => .add
  | .lengthened => .aush

/-- Preserve both the lexical identity and the effective version of aṣṭan.
The route that licensed the ending is unavailable to the merger. -/
structure Joint where
  word : Word
  long : Bool
  ending : Suffix
  mode : Register
  next : Stop
  deriving DecidableEq

def joint (x : Input) (z : Choice) : Joint :=
  ⟨x.word,z == .lengthened,suffix z,x.mode,x.next⟩

def single (x : Input) (e : Suffix) : Declension.Request Declension.Singular :=
  ⟨singular x,x.c,x.n,citation e⟩

def plural (x : Input) (long : Bool) (e : Suffix) :
    Declension.Request Declension.Plural :=
  ⟨⟨stem long .eight,.numeral "aṣṭan".data .independent,x.g⟩,x.c,x.n,citation e⟩

def select (x : Input) : Choice → Bool
  | .silent => x.word != .eight &&
      Declension.singularRun .elision (single x .zero)
  | .regular => x.word != .eight &&
      Declension.singularRun .am (single x .am) &&
      !Declension.singularRun .ban (single x .am)
  | .protectedAm => x.word != .eight &&
      Declension.singularRun .am (single x .am) &&
      Declension.singularRun .ban (single x .am)
  | .marked => x.word != .eight &&
      Declension.singularRun .add (single x .add)
  | .retainedN => x.word == .eight && decide (x.g = .neuter) &&
      prepared x false && Declension.run (.both .pl) Declension.drop (plural x false .zero)
  | .lengthened => x.word == .eight && decide (x.g = .neuter) &&
      prepared x true && Declension.run (.both .pl) Declension.eight (plural x true .aush)

/-- An independent division by the lexical and grammatical analysis.
The singular veto is recorded separately from ordinary am. -/
def AFinal : Word → Prop
  | .a _ => True
  | _ => False

def Eligible (x : Input) (z : Choice) : Prop :=
  Direct x ∧ x.g = .neuter ∧
    match z with
    | .silent => x.word ≠ .eight ∧ x.n = .sg ∧ ¬ AFinal x.word
    | .regular => x.word ≠ .eight ∧ x.n = .sg ∧ AFinal x.word ∧
        ¬Declension.five (head x.word) ∧ ¬Declension.forbidden x.mode (head x.word)
    | .protectedAm => x.word ≠ .eight ∧ x.n = .sg ∧ AFinal x.word ∧
        Declension.forbidden x.mode (head x.word)
    | .marked => x.word ≠ .eight ∧ x.n = .sg ∧ AFinal x.word ∧
        Declension.five (head x.word) ∧ ¬Declension.forbidden x.mode (head x.word)
    | .retainedN | .lengthened => x.word = .eight ∧ x.n = .pl

private theorem short (x : Input) : Declension.shortA (singular x) ↔ AFinal x.word := by
  rw [Declension.shortA,← List.getLast?_eq_some_iff]
  cases h : x.word <;> simp [singular,h,stem,AFinal] <;> decide

private theorem longSlot (x : Input) :
    Declension.run (.both .pl) Declension.eight (plural x true .aush) = true ↔
      Direct x ∧ x.n = .pl := by
  rw [Declension.eightLong.iff_spec,Declension.eightSpec]
  exact ⟨fun h => h.1,fun h => ⟨h,⟨rfl,Or.inl rfl⟩,rfl⟩⟩

private theorem shortSlot (x : Input) :
    Declension.run (.both .pl) Declension.drop (plural x false .zero) = true ↔
      Direct x ∧ x.n = .pl := by
  rw [Declension.satLuk.iff_spec,Declension.dropSpec]
  refine ⟨fun h => h.1,fun h => ⟨h,⟨?_,?_⟩,rfl⟩⟩
  · exact ⟨by decide,Or.inr ⟨"aṣṭa".toList,rfl⟩⟩
  · exact fun bad => (by decide : stem false .eight ≠ "aṣṭā".data) bad.1

-- connects: Panini.Certified.PronounChanges | Panini.Certified.Declension | select_iff | Both optional aṣṭan stems reach their own suP replacement, while the singular veto restores only am.
theorem select_iff (x : Input) (z : Choice) : select x z = true ↔ Eligible x z := by
  have sm : (singular x).mode = x.mode := rfl
  have sg : (singular x).gender = x.g := rfl
  have sh : (singular x).head = head x.word := rfl
  have both : Declension.Slot (.both .sg) x.c x.n ↔ Direct x ∧ x.n = .sg := Iff.rfl
  cases z with
  | retainedN | lengthened =>
    simp only [select,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,longSlot,shortSlot,Eligible]
    all_goals
      exact ⟨fun ⟨⟨⟨e,g⟩,_⟩,d,n⟩ => ⟨d,g,e,n⟩,
        fun ⟨d,g,e,n⟩ => ⟨⟨⟨e,g⟩,preparation x _ d n⟩,d,n⟩⟩
  | silent | regular | protectedAm | marked =>
    simp only [select,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,bne_iff_ne,
      Declension.neuterLuk.iff_spec,Declension.neuterAm.iff_spec,
      Declension.fiveNeuters.iff_spec,Declension.prohibitions.iff_spec,
      single,Declension.singularSpec,Declension.condition,citation,short,sm,sg,sh,
      both,Eligible]
    all_goals
      by_cases f : Declension.forbidden x.mode (head x.word) <;>
        simp [f,and_assoc,and_left_comm,and_comm]
    all_goals exact fun n g _ a d => ⟨n,g,a,d⟩

def Selection (x : Input) (z : Choice) (j : Joint) := Eligible x z ∧ j = joint x z

theorem available (x : Input) : Domain x ↔ ∃ z j, Selection x z j := by
  constructor
  · rintro ⟨d,g,⟨e,n⟩ | ⟨e,n⟩⟩
    · by_cases a : AFinal x.word
      · by_cases f : Declension.forbidden x.mode (head x.word)
        · exact ⟨.protectedAm,_,⟨d,g,e,n,a,f⟩,rfl⟩
        · by_cases k : Declension.five (head x.word)
          · exact ⟨.marked,_,⟨d,g,e,n,a,k,f⟩,rfl⟩
          · exact ⟨.regular,_,⟨d,g,e,n,a,k,f⟩,rfl⟩
      · exact ⟨.silent,_,⟨d,g,e,n,a⟩,rfl⟩
    · exact ⟨.retainedN,_,⟨d,g,e,n⟩,rfl⟩
  · rintro ⟨z,_,⟨d,g,h⟩,_⟩
    refine ⟨d,g,?_⟩
    cases z <;> first | exact Or.inl ⟨h.1,h.2.1⟩ | exact Or.inr h

def selection : Pass Input Choice Joint where
  accepts := Domain
  allows := Selection
  run x := (choices.filter (select x)).map (fun z => (z,joint x z))
  checked := by
    intro x z j
    have all : z ∈ choices := by cases z <;> decide
    simp [List.mem_map,select_iff,Selection,all,eq_comm (a := j)]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,e⟩
      exact ⟨h,e⟩
    · rintro ⟨h,e⟩
      exact ⟨z,⟨all,h⟩,rfl,e⟩
  progress := available

/-! ## Changing the host at the effective ending -/

inductive Tip where
  | i | u | a | au | m | d
  deriving DecidableEq

structure Edge where
  body : List Char
  tip : Tip
  next : Stop
  deriving DecidableEq

inductive Edit where
  | exposed | firstVowel | cutTi | cutN | vrddhi
  deriving DecidableEq

/-- The consulted ḍit query uses SLP1 q as the marker. The seven
trunks here have identical IAST and SLP1 encodings. -/
def cut (b : AStem) : StemElisions.Bha :=
  {prior := [],part := .other,body := stem false (.a b),bha := false,
   following := {series := .nominal,sounds := ['a','d'],marks := ['q']},
   out := (stem false (.a b)).dropLast}

def joinAm (r : Register) : Sandhi.Nominal :=
  ⟨⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.basic .a]⟩,.am,r == .vedic⟩

def joinAu : Sandhi.Window :=
  ⟨Sandhi.aa,Sandhi.basic .au,true,[Sandhi.basic .au]⟩

/-- A word-final n of aṣṭan, without any overt affix, in either direct
plural. The attested ṅi and address environments of 8.2.8 are absent. -/
def nAtEdge : WordEndings.Nominal :=
  let f : List B126.Phone := [.p .a,.p .«ṣ»,.p .«ṭ»,.p .a]
  {front := f,last := .p .n,neuter := true,following := .other,out := f}

def bare := WordEndings.dropN nAtEdge &&
  !WordEndings.preserveN {nAtEdge with out := nAtEdge.front ++ [nAtEdge.last]}

private theorem cut_ok (b : AStem) : StemElisions.tiDrop (cut b) = true := by
  apply (StemElisions.exactTiDrop.iff_spec _).mpr
  exact ⟨by simp [cut], 'a', [], by simp [cut,stem], by decide, by simp⟩

private theorem am_ok (r : Register) : Sandhi.accusative (joinAm r) = true := by
  apply (Sandhi.exactAm.iff_spec _).mpr
  exact ⟨rfl,by unfold Sandhi.Ak; cases r <;> decide,rfl,rfl,Or.inl rfl⟩

private theorem au_ok : Sandhi.elevated joinAu = true := by
  apply (Sandhi.exactVrddhi.iff_spec _).mpr
  exact ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.au,rfl,by decide⟩

private theorem bare_ok : bare = true := by
  rw [bare,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    WordEndings.exactDropN.iff_spec,WordEndings.exactPreserveN.iff_spec]
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,?_⟩
  simp [WordEndings.PreserveNSpec,nAtEdge]

def merge (j : Joint) : Option (Edit × Edge) :=
  match j.word,j.long,j.ending with
  | .i p,false,.zero => some (.exposed,⟨p.toList,.i,j.next⟩)
  | .u p,false,.zero => some (.exposed,⟨p.toList,.u,j.next⟩)
  | .a b,false,.am =>
    if Sandhi.accusative (joinAm j.mode) then
      some (.firstVowel,⟨stem false (.a b),.m,j.next⟩)
    else none
  | .a b,false,.add =>
    let edit := cut b
    if StemElisions.tiDrop edit then
      some (.cutTi,⟨edit.out ++ edit.following.sounds.dropLast,.d,j.next⟩)
    else none
  | .eight,false,.zero =>
    if bare then some (.cutN,⟨(stem false .eight).dropLast.dropLast,.a,j.next⟩)
    else none
  | .eight,true,.aush =>
    if Sandhi.elevated joinAu then
      some (.vrddhi,⟨(stem true .eight).dropLast,.au,j.next⟩)
    else none
  | _,_,_ => none

def Ready (j : Joint) : Prop :=
  match j.word with
  | .i _ | .u _ => j.long = false ∧ j.ending = .zero
  | .a _ => j.long = false ∧ (j.ending = .am ∨ j.ending = .add)
  | .eight => (j.long = false ∧ j.ending = .zero) ∨ (j.long = true ∧ j.ending = .aush)

/-- Conditions refer to the whole pronounced edge, independently of the
runtime cuts and marker encoding. The prefix of each vowel-final input
is preserved. Luk licenses two distinct kinds of surviving edge. -/
def Fusion (j : Joint) (k : Edit) (e : Edge) : Prop :=
  match j.word with
  | .i p => j.long = false ∧ j.ending = .zero ∧
      k = .exposed ∧ e = ⟨p.toList,.i,j.next⟩
  | .u p => j.long = false ∧ j.ending = .zero ∧
      k = .exposed ∧ e = ⟨p.toList,.u,j.next⟩
  | .a b => j.long = false ∧
      ((j.ending = .am ∧ k = .firstVowel ∧ e = ⟨b.trunk.data ++ ['a'],.m,j.next⟩) ∨
       (j.ending = .add ∧ k = .cutTi ∧ e = ⟨b.trunk.data ++ ['a'],.d,j.next⟩))
  | .eight =>
      (j.long = false ∧ j.ending = .zero ∧ k = .cutN ∧ e = ⟨"aṣṭ".data,.a,j.next⟩) ∨
      (j.long = true ∧ j.ending = .aush ∧ k = .vrddhi ∧ e = ⟨"aṣṭ".data,.au,j.next⟩)

-- connects: Panini.Certified.StemElisions | Panini.Certified.Sandhi | merge_iff | Technical adḍ removes the stem vowel first, am shares it, auś merges with ā, and luk exposes the stem alone.
theorem merge_iff (j : Joint) (k : Edit) (e : Edge) :
    merge j = some (k,e) ↔ Fusion j k e := by
  rcases j with ⟨w,l,s,r,o⟩
  cases w <;> cases l <;> cases s <;>
    simp [merge,Fusion,am_ok,cut_ok,bare_ok,au_ok,eq_comm (a := k),eq_comm (a := e)]
  all_goals simp [cut,stem,rawEight] <;> rfl

def merger : Pass Joint Edit Edge where
  accepts := Ready
  allows := Fusion
  run j := (merge j).toList
  checked := by
    intro j k e
    simp [merge_iff]
  progress := by
    rintro ⟨w,l,s,r,o⟩
    cases w <;> cases l <;> cases s <;> simp [Ready,Fusion]

theorem selected_ready : selection.Feeds merger := by
  rintro x z j ⟨h,rfl⟩
  change Ready (joint x z)
  cases z <;> cases e : x.word <;>
    simp [Eligible,e,AFinal,Ready,joint,suffix] at h ⊢

/-! ## The right neighbour sees the pronounced edge -/

def sound : Tip → Sound
  | .i => .i | .u => .u | .a => .a | .au => .au
  | .m => .m | .d => .d

def letters : Tip → String
  | .i => "i" | .u => "u" | .a => "a" | .au => "au"
  | .m => "m" | .d => "d"

def nasal (e : Edge) :=
  Sibilants.finalM
    (Sibilants.propose (Sibilants.lit (sound e.tip)) (Sibilants.lit (onset e.next)) .anusvara)

def hard (e : Edge) :=
  ConsonantChoice.hardContact {x := sound e.tip,right := [onset e.next],out := .t}

def Unvoiced (s : Stop) := s = .k ∨ s = .t ∨ s = .p

private theorem nasal_iff (e : Edge) : nasal e = true ↔ e.tip = .m := by
  have hal : Sibilants.Hal (Sibilants.lit (onset e.next)) := by
    exact ⟨onset e.next,rfl,by cases e.next <;> decide⟩
  unfold Sibilants.lit at hal
  rw [nasal,Sibilants.exactFinalM.iff_spec]
  cases eq : e.tip <;> simp [Sibilants.FinalMSpec,Sibilants.propose,
    Sibilants.Output,Sibilants.lit,sound,eq,hal]

private theorem hard_iff (e : Edge) : hard e = true ↔ e.tip = .d ∧ Unvoiced e.next := by
  rw [hard,ConsonantChoice.exactHard.iff_spec,ConsonantChoice.HardContactSpec]
  have car : ConsonantChoice.Car (sound e.tip) .t ↔ e.tip = .d := by
    cases e.tip <;> simp [ConsonantChoice.Car,sound]
  rw [car,and_comm]
  apply and_congr_right
  intro _
  cases e.next <;> simp [onset,Unvoiced]

inductive Effect where
  | unchanged | anusvara | voiceless
  deriving DecidableEq

def issue (e : Edge) : Effect × String :=
  if nasal e then (.anusvara,String.mk e.body ++ "ṃ")
  else if hard e then (.voiceless,String.mk e.body ++ "t")
  else (.unchanged,String.mk e.body ++ letters e.tip)

def Boundary (e : Edge) (a : Effect) (w : String) :=
  (e.tip = .m ∧ a = .anusvara ∧ w = String.mk e.body ++ "ṃ") ∨
  (e.tip = .d ∧ Unvoiced e.next ∧ a = .voiceless ∧ w = String.mk e.body ++ "t") ∨
  (e.tip ≠ .m ∧ ¬(e.tip = .d ∧ Unvoiced e.next) ∧ a = .unchanged ∧
    w = String.mk e.body ++ letters e.tip)

-- connects: Panini.Certified.Sibilants | Panini.Certified.ConsonantChoice | boundary_iff | Only a pronounced m feeds anusvāra and only a pronounced d changes to t before the three voiceless stops.
theorem boundary_iff (e : Edge) (a : Effect) (w : String) :
    issue e = (a,w) ↔ Boundary e a w := by
  cases h : e.tip <;> by_cases u : Unvoiced e.next <;>
    simp [issue,nasal_iff,hard_iff,Boundary,h,u,eq_comm (a := a),eq_comm (a := w)]

def contact : Pass Edge Effect String where
  accepts _ := True
  allows := Boundary
  run e := [issue e]
  checked e a w := by simp [← boundary_iff,eq_comm]
  progress e := iff_of_true trivial
    ⟨(issue e).1,(issue e).2,(boundary_iff _ _ _).mp rfl⟩

def ending := merger.chain contact (fun _ _ _ _ => trivial)
def grammar := selection.chain ending selected_ready
abbrev History := Choice × Joint × Edit × Edge × Effect

def Licensed (x : Input) (h : History) (w : String) :=
  Selection x h.1 h.2.1 ∧ Fusion h.2.1 h.2.2.1 h.2.2.2.1 ∧
    Boundary h.2.2.2.1 h.2.2.2.2 w

-- connects: Panini.Certified.Declension | Panini.Certified.WordEndings | histories | Each direct neuter replacement reaches a pronounced edge, including n-loss when plural luk leaves aṣṭan at word end.
theorem histories (x : Input) (h : History) (w : String) :
    (h,w) ∈ grammar.run x ↔ Licensed x h w := grammar.checked x h w

theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ h, Licensed x h w := grammar.realizes x w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-- Every licensed intermediate extends, including both plural branches. -/
theorem continues {x : Input} {z : Choice} {j : Joint} (h : Selection x z j) :
    ∃ tail w, ((z,j,tail),w) ∈ grammar.run x :=
  selection.continues ending selected_ready ((selection.checked x z j).mpr h)

/-- Structural termination: six tests and at most one internal operation
and one external operation for each result, with no re-entry. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 6 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  have each (j : Joint) : (ending.outputs j).length ≤ 1 := by
    rw [ending,Pass.outputs_chain]
    change (((merge j).toList.map Prod.snd).flatMap contact.outputs).length ≤ 1
    cases merge j <;> simp [Pass.outputs,contact]
  have sum (l : List Joint) : (l.flatMap ending.outputs).length ≤ l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons j t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm t.length]
      exact Nat.add_le_add (each j) ih
  apply Nat.le_trans (sum _)
  simp only [Pass.outputs,selection,List.length_map]
  exact List.length_filter_le _ choices

def sample : Input := {word := .a .itara,c := .nom,n := .sg,next := .k}

theorem contrasts :
    grammar.outputs sample = ["itarat"] ∧
    grammar.outputs {sample with next := .g} = ["itarad"] ∧
    grammar.outputs {sample with mode := .vedic} = ["itaraṃ"] ∧
    grammar.outputs {sample with word := .a .ekatara,c := .acc} = ["ekataraṃ"] ∧
    grammar.outputs {sample with word := .a .katara,c := .acc} = ["katarat"] ∧
    grammar.outputs {sample with word := .a .nema} = ["nemaṃ"] := by decide +kernel

theorem loss_and_rejection :
    grammar.outputs {sample with word := .i "dadh",next := .t} = ["dadhi"] ∧
    grammar.outputs {sample with word := .u "madh",c := .acc,next := .p} = ["madhu"] ∧
    grammar.outputs {sample with word := .eight,c := .acc,n := .pl} = ["aṣṭa","aṣṭau"] ∧
    grammar.outputs {sample with word := .eight} = [] ∧
    grammar.outputs {sample with g := .masculine} = [] ∧
    grammar.outputs {sample with n := .du} = [] ∧
    grammar.outputs {sample with c := .loc} = [] := by decide +kernel

/-- Both surviving kinds of bare stem, and only these, have no audible
suffix. A coalesced am or auś cannot be reanalysed as luk. -/
theorem zero_iff (x : Input) (h : History) (w : String)
    (r : (h,w) ∈ grammar.run x) :
    h.2.1.ending = .zero ↔ h.2.2.1 = .exposed ∨ h.2.2.1 = .cutN := by
  have m := ((histories x h w).mp r).2.1
  rcases h with ⟨z,⟨v,l,s,r,o⟩,k,e,b⟩
  change s = .zero ↔ k = .exposed ∨ k = .cutN
  cases v <;> simp [Fusion] at m
  · rcases m with ⟨_,⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩⟩ <;> decide
  · rcases m with ⟨_,rfl,rfl,_⟩
    decide
  · rcases m with ⟨_,rfl,rfl,_⟩
    decide
  · rcases m with ⟨_,rfl,rfl,_⟩ | ⟨_,rfl,rfl,_⟩ <;> decide

/-- A spelling alone cannot justify an invented overt ending. -/
theorem no_phantom (x : Input) (h : History) (w : String)
    (r : (h,w) ∈ grammar.run x) (a : h.2.2.1 = .exposed) :
    h.2.1.ending = .zero ∧ h.2.2.2.2 = .unchanged := by
  have m := ((histories x h w).mp r).2.1
  have c := ((histories x h w).mp r).2.2
  rcases h with ⟨z,⟨v,l,s,r,o⟩,k,e,b⟩
  change k = .exposed at a
  subst k
  cases v <;> simp [Fusion] at m
  all_goals
    rcases m with ⟨_,rfl,rfl⟩
    simp [Boundary] at c
    exact ⟨rfl,c.1⟩

end Panini.Whole.NeuterEnd
