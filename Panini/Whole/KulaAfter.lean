import Panini.Whole.Descendant
import Panini.Certified.Lineage
import Panini.Certified.StemOptions

/-!
# Kula, descriptive descent and evaluation of a gotra source

One proposed attachment in 4.1.135–142 and 146–149. The comparison takes
the derivational branch with a dependent genitive, either general descent
on an initial source or nonfeminine young descent from one gotra layer.
The earlier comparison covers aṇ / iñ, phak after yañ or iñ and ḍhak
on a feminine formation or eligible disyllabic i stem. No proper-name
override of 4.1.113, additional gaṇa, rank, martial, seer, or independent
luk ground. Every applicable exception here displaces that comparison.
The optional alternatives are recovered *within* the exceptions, including
the ordinary continuation in 148. Coincident grants produce one marked
suffix. No claim about incompatible lexical analyses or further rules.

Kāśikā and Nyāsa on denotation, lexical supplements, class reference,
the contrast of compound members with bahuc, and inherited options
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.135.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.136.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.137.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.138.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.140.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.141.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.142.htm

Follow the project lexical keys, the three distinct defaults displaced
in 146, the technical gotra reading and young continuation in 147, and
the closed enumerations of 148 and 149. The uncensured phiñ example
in 149 explicitly calls for 2.4.58 on the new aṇ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.147.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.149.htm

Input supplies vowel-bearing lower-case IAST lexemes without hiatus,
immediate cuts in their juncture spellings, the feminine formation of
the source separately from its referent, denotation and community.
The source history uses the known affixes of B068. A feminine formation
is outside this list of preceding *descent* layers. We return the
current citation and surviving descent layers before further sound
changes, accent or inflection.
-/

namespace Panini.Whole.KulaAfter
open Certified FamilyNames
open Batch.B068 (Affix)

structure Request where
  family : Family
  shape : Lineage.Structure := .single
  femaleEnding : Option String := none
  woman : Bool := false
  animal : Bool := false
  expressed : Lineage.Kind := .individual
  sauvira : Bool := false
  censure : Bool := false

def inner : List Layer → Option Affix
  | [⟨.gotra,.known a⟩] => some a
  | _ => none

theorem inner_iff (xs : List Layer) (a : Affix) :
    inner xs = some a ↔ xs = [⟨.gotra,.known a⟩] := by
  unfold inner
  split
  · simp
  · rename_i h
    exact ⟨by simp,fun e => False.elim (h a e)⟩

def Cut (q : Request) : Prop :=
  match q.shape with
  | .single => True
  | .compound x y => x ≠ "" ∧ y ≠ "" ∧ q.family.stem = x ++ y
  | .preposedAffix a y => a = "bahuc" ∧ y ≠ "" ∧ q.family.stem = "bahu" ++ y

def cut (q : Request) :=
  match q.shape with
  | .single => true
  | .compound x y => x != "" && y != "" && q.family.stem == x ++ y
  | .preposedAffix a y => a == "bahuc" && y != "" && q.family.stem == "bahu" ++ y

def Domain (q : Request) :=
  Eligible q.family ∧ Cut q ∧ q.family.feminine = false ∧
  ((q.family.grade = .general ∧ q.family.history = []) ∨
   (q.family.grade = .young ∧ ∃ a, q.family.history = [⟨.gotra,.known a⟩]))

def valid (q : Request) :=
  Descendant.authorized q.family && cut q && !q.family.feminine &&
    ((q.family.grade == .general && q.family.history.isEmpty) ||
     (q.family.grade == .young && (inner q.family.history).isSome))

theorem valid_iff (q : Request) : valid q = true ↔ Domain q := by
  have h : cut q = true ↔ Cut q := by
    cases c : q.shape <;> simp [cut,Cut,c,and_assoc]
  simp [valid,Domain,Descendant.authorized_iff,h,Option.isSome_iff_exists,inner_iff,and_assoc]

def phones : List Char → List Lineage.Sound
  | [] => []
  | 'a' :: 'i' :: cs => .vowel "ai" :: phones cs
  | 'a' :: 'u' :: cs => .vowel "au" :: phones cs
  | c :: cs =>
    (if "aāiīuūṛṝḷeo".toList.contains c then Lineage.Sound.vowel (String.singleton c)
     else .consonant (String.singleton c)) :: phones cs

def spelling : Affix → String
  | .«aṇ» => "aṇ" | .«iñ» => "iñ" | .«añ» => "añ" | .«yañ» => "yañ"
  | .phak => "phak" | .«phiñ» => "phiñ" | .«cphañ» => "cphañ"
  | .«phañ» => "phañ" | .«ḍhak» => "ḍhak"

def origin (q : Request) : Lineage.Origin :=
  match q.femaleEnding, inner q.family.history with
  | some a,_ => .feminine a
  | none,some a => .patronymic (spelling a)
  | none,none => .simple

def site (q : Request) : Lineage.Site :=
  {frame := q.family.toFrame, shape := q.shape, origin := origin q,
   sounds := phones q.family.stem.toList, expressed := q.expressed,
   gotra := (inner q.family.history).isSome, femaleSource := q.woman,
   vrddha := Batch.B069.vrddha q.family.stem, quadruped := q.animal,
   sauvira := q.sauvira, censure := q.censure}

inductive Token where
  | an | inj | phak | dhak | dhanj | yat | gha | kha | dhakanj | anj | khanj | thak | na | cha
  deriving DecidableEq, Repr

def Token.text : Token → String
  | .an => "aṇ" | .inj => "iñ" | .phak => "phak" | .dhak => "ḍhak"
  | .dhanj => "ḍhañ" | .yat => "yat" | .gha => "gha" | .kha => "kha"
  | .dhakanj => "ḍhakañ" | .anj => "añ" | .khanj => "khañ"
  | .thak => "ṭhak" | .na => "ṇa" | .cha => "cha"

def Token.mark : Token → Mark
  | .an => .known .«aṇ» | .inj => .known .«iñ» | .phak => .known .phak
  | .dhak => .known .«ḍhak» | .anj => .known .«añ»
  | t => .other t.text

def trial (q : Request) (t : Token) : Lineage.Query :=
  ⟨site q,q.family.source,(q.family.stem,t.text)⟩

/-! ## The proposal that stands to be displaced -/

def name (q : Request) : FamilyNames.Name :=
  ⟨q.family,none,Batch.B069.vrddha q.family.stem,
    match q.femaleEnding with | some a => .feminine a | none => .basic⟩

def dhak (q : Request) :=
  marked ⟨name q,attach q.family .«ḍhak»⟩ ||
    Lineage.offer Lineage.shortI (trial q .dhak)

def Dhak (q : Request) :=
  (∃ a, q.femaleEnding = some a) ∨
    (Lineage.Two (site q).sounds ∧ Lineage.FinalI (site q).sounds ∧
      origin q ≠ .patronymic "iñ" ∧ origin q ≠ .other "iñ")

theorem dhak_iff (q : Request) (v : Domain q) : dhak q = true ↔ Dhak q := by
  have d : Descent (site q).frame := v.1.1
  cases e : q.femaleEnding <;>
    simp [dhak,Dhak,exactMarked.iff_spec,markedReading,name,NameCondition,FeminineBase,
      e,Offer,v.1,Lineage.exactShortI.iff_spec,Lineage.Grant,Lineage.Permits,
      Lineage.ShortISpec,trial,d,show (site q).frame = q.family.toFrame from rfl,
      v.1.1,show (site q).origin = origin q from rfl,Token.text]

def Phak (q : Request) :=
  q.family.grade = .young ∧
  (q.family.history = [⟨.gotra,.known .«yañ»⟩] ∨
   q.family.history = [⟨.gotra,.known .«iñ»⟩])

def LastA (q : Request) := ∃ xs, q.family.stem.toList = xs ++ ['a']

def Earlier (q : Request) (b : Token) :=
  (Dhak q ∧ b = .dhak) ∨ (¬Dhak q ∧
    ((Phak q ∧ b = .phak) ∨ (¬Phak q ∧
     ((LastA q ∧ b = .inj) ∨ (¬LastA q ∧ b = .an)))))

def ordinary (q : Request) : Token :=
  if dhak q then .dhak
  else if laterPhak ⟨q.family,attach q.family .phak⟩ then .phak
  else if (Descendant.regular {family := q.family}).2 = .«iñ» then .inj else .an

-- connects: Panini.Certified.FamilyNames | Panini.Certified.Lineage | ordinary_iff | Compare an actual feminine or disyllabic source with the gotra continuation and short-a default on the authorized occurrence.
theorem ordinary_iff (q : Request) (v : Domain q) (b : Token) :
    b = ordinary q ↔ Earlier q b := by
  have p : laterPhak ⟨q.family,attach q.family .phak⟩ = true ↔ Phak q := by
    simp [exactLaterPhak.iff_spec,laterReading,Phak,Offer,v.1.1,v.2.2.1]
  have a : (Descendant.regular {family := q.family}).2 = .«iñ» ↔ LastA q := by
    have u := (Descendant.regular_iff {family := q.family} v.1 _).mp rfl
    rcases u with ⟨h,e⟩|⟨h,e⟩
    · exact iff_of_true (by rw [e]) h
    · exact iff_of_false (by simp [e]) h
  by_cases h : Dhak q
  · simp [ordinary,Earlier,dhak_iff q v,h]
  by_cases k : Phak q
  · simp [ordinary,Earlier,dhak_iff q v,h,p,k]
  by_cases l : LastA q <;> simp [ordinary,Earlier,dhak_iff q v,h,p,k,a,l]

/-! ## All exceptional grounds for this same slot

The 148 test uses the real family and offers the new marked proposal
against its history. In 149 the origin at the site comes from this
same history, with an outer feminine formative taking precedence.
-/

open FeminineDerivations.Descent (Sauvira insult insultSpec exactScorn)

def regional (q : Request) (t : Token) : Sauvira :=
  ⟨⟨q.family,.attach q.family.source q.family.stem t.mark⟩,q.sauvira,q.censure⟩

def special (q : Request) (t : Token) : Bool :=
  let give := fun c => Lineage.offer c (trial q t)
  give (fun s => Lineage.whenTrue s.quadruped ["ḍhañ"]) ||
    give (Lineage.fromKeys Lineage.grsti ["ḍhañ"]) ||
    give Lineage.king || give Lineage.ksatra ||
    give Lineage.kula || give Lineage.familyChoices ||
    give (Lineage.fromKeys ["mahākula"] ["añ","khañ","kha"]) ||
    give (Lineage.fromKeys ["duṣkula"] ["ḍhak","kha"]) ||
    give (Lineage.fromKeys Lineage.revati ["ṭhak"]) ||
    give Lineage.maternalCensure || insult (regional q t) || give Lineage.phi

def Specific (q : Request) (t : Token) : Prop :=
  let s := site q
  let k := q.family.stem
  let a := t.text
  (q.animal = true ∧ a = "ḍhañ") ∨ Lineage.Grsti s a ∨
  ((k = "śvaśura" ∨ (k = "rājan" ∧ q.expressed = .ksatriya)) ∧ a = "yat") ∨
  (k = "kṣatra" ∧ q.expressed = .ksatriya ∧ a = "gha") ∨
  (Lineage.EndsKula s ∧ a = "kha") ∨
  (Lineage.SimpleKula s ∧ (a = "kha" ∨ a = "yat" ∨ a = "ḍhakañ")) ∨
  (k = "mahākula" ∧ (a = "kha" ∨ a = "añ" ∨ a = "khañ")) ∨
  (k = "duṣkula" ∧ (a = "kha" ∨ a = "ḍhak")) ∨
  (k ∈ Lineage.revati ∧ a = "ṭhak") ∨
  (q.woman = true ∧ s.gotra = true ∧ q.censure = true ∧ (a = "ṭhak" ∨ a = "ṇa")) ∨
  insultSpec (regional q t) ∨
  (s.origin = .patronymic "phiñ" ∧ s.gotra = true ∧ s.vrddha = true ∧
   q.sauvira = true ∧ q.censure = true ∧
   (k = "yāmundāyani" ∨ k = "sauyāmāyani" ∨ k = "vārṣyāyaṇi") ∧
   (a = "ṭhak" ∨ a = "cha"))

theorem special_iff (q : Request) (v : Domain q) (t : Token) :
    special q t = true ↔ Specific q t := by
  simp only [special,Specific,Bool.or_eq_true,Lineage.exactQuadruped.iff_spec,
    Lineage.exactGrsti.iff_spec,Lineage.exactKing.iff_spec,Lineage.exactKsatra.iff_spec,
    Lineage.exactKula.iff_spec,Lineage.exactUncompounded.iff_spec,Lineage.exactGreat.iff_spec,
    Lineage.exactDuskula.iff_spec,Lineage.exactRevati.iff_spec,Lineage.exactCensure.iff_spec,
    exactScorn.iff_spec,Lineage.exactPhi.iff_spec,Lineage.Grant,Lineage.Permits,trial,
    site,v.1.1,true_and,or_assoc]

def pool : List Token :=
  [.an,.inj,.phak,.dhak,.dhanj,.yat,.gha,.kha,.dhakanj,.anj,.khanj,.thak,.na,.cha]

def effective (q : Request) : List Token :=
  let xs := pool.filter (special q)
  if xs.isEmpty then [ordinary q] else xs

def Wins (q : Request) (b t : Token) :=
  Earlier q b ∧ (Specific q t ∨ ((¬∃ a, Specific q a) ∧ t = b))

theorem effective_iff (q : Request) (v : Domain q) (b t : Token) :
    (b = ordinary q ∧ t ∈ effective q) ↔ Wins q b t := by
  have mem (x : Token) : x ∈ pool.filter (special q) ↔ Specific q x := by
    have hx : x ∈ pool := by cases x <;> decide
    simp [hx,special_iff q v]
  have next (xs : List Token) :
      t ∈ (if xs.isEmpty then [ordinary q] else xs) ↔
      t ∈ xs ∨ ((¬∃ a, a ∈ xs) ∧ t = ordinary q) := by
    cases xs <;> simp
  rw [effective,next,Wins,← ordinary_iff q v]
  simp only [mem]
  exact and_congr_right fun e => by rw [e]

structure Stage where
  family : Family
  token : Token

def introduce : Pass Request Token Stage where
  accepts := Domain
  allows q b s := Domain q ∧ s.family = q.family ∧ Wins q b s.token
  run q :=
    if valid q then (effective q).map fun t => (ordinary q,⟨q.family,t⟩)
    else []
  checked := by
    rintro q b ⟨f,t⟩
    by_cases v : Domain q
    · simp only [valid_iff,v,if_true,true_and,← effective_iff q v,List.mem_map]
      constructor
      · rintro ⟨a,h,e⟩
        cases e
        exact ⟨rfl,rfl,h⟩
      · rintro ⟨rfl,rfl,h⟩
        exact ⟨t,h,rfl⟩
    · simp [valid_iff,v]
  progress := by
    intro q
    constructor
    · intro v
      by_cases h : ∃ t, Specific q t
      · obtain ⟨t,a⟩ := h
        exact ⟨ordinary q,⟨q.family,t⟩,v,rfl,(ordinary_iff q v _).mp rfl,.inl a⟩
      · exact ⟨ordinary q,⟨q.family,ordinary q⟩,v,rfl,
          (ordinary_iff q v _).mp rfl,.inr ⟨h,rfl⟩⟩
    · rintro ⟨_,_,v,_⟩
      exact v

/-! ## Fate of the outer layer

The actual chosen token enters the 2.4.58 query. Only a gotra with
the ñ marker can satisfy that rule in our inventory and social scope.
The old layers remain even when the new layer disappears.
-/

def key (f : Family) := ((inner f.history).map spelling).getD ""

def probe (m : Stage) : StemOptions.Young :=
  {left := [m.family.stem], token := m.token.text, result := (.luk,[m.family.stem]),
   meaning := if m.family.grade == .young then .young else .other,
   stem := m.family.stem, isGotra := (inner m.family.history).isSome,
   inner := key m.family,
   markers := if (key m.family).toList.getLast? == some 'ñ' then ["ñ"] else []}

def Nit (f : Family) :=
  ∃ a, f.history = [⟨.gotra,.known a⟩] ∧
    a ∈ [Affix.«iñ»,.«añ»,.«yañ»,.«phiñ»,.«cphañ»,.«phañ»]

def Drops (m : Stage) :=
  m.family.grade = .young ∧ Nit m.family ∧ (m.token = .an ∨ m.token = .inj)

private theorem previous (f : Family) :
    ((inner f.history).isSome = true ∧
      (key f = "ṇya" ∨ (key f).toList.getLast? = some 'ñ')) ↔ Nit f := by
  simp only [Nit,← inner_iff,key]
  cases inner f.history with
  | none => simp
  | some a => cases a <;> decide

theorem drops_iff (m : Stage) :
    StemOptions.lineage (probe m) = true ↔ Drops m := by
  have tok : (m.token.text = "aṇ" ∨ m.token.text = "iñ") ↔
      (m.token = .an ∨ m.token = .inj) := by
    cases m.token <;> decide
  have g : (if m.family.grade == .young then StemOptions.Meaning.young else .other) =
      .young ↔ m.family.grade = .young := by
    cases m.family.grade <;> decide
  have k : ("ñ" : String) ∈
      (if (key m.family).toList.getLast? == some 'ñ' then ["ñ"] else []) ↔
      (key m.family).toList.getLast? = some 'ñ' := by
    split <;> simp_all
  simp only [StemOptions.exactLineage.iff_spec,StemOptions.Lineage,StemOptions.Younger,
    StemOptions.Removed,probe,tok,g,k,Drops,← previous]
  simp [and_assoc,and_left_comm,and_comm]

def result (m : Stage) (b : Bool) : Descendant.Word :=
  ⟨m.family.source,m.family.stem,if b then m.family.history else
    ⟨m.family.grade,m.token.mark⟩ :: m.family.history⟩

def Fate (m : Stage) (b : Bool) (w : Descendant.Word) :=
  (b = true ↔ Drops m) ∧ w = result m b

def release : Pass Stage Bool Descendant.Word where
  accepts _ := True
  allows := Fate
  run m := let b := StemOptions.lineage (probe m)
           [(b,result m b)]
  checked := by
    intro m b w
    rw [List.mem_singleton,Prod.mk.injEq,Fate,← drops_iff]
    cases b <;> cases StemOptions.lineage (probe m) <;> simp
  progress := by
    intro m
    exact iff_of_true trivial ⟨_,_,drops_iff m,rfl⟩

abbrev Path := Token × Stage × Bool

def grammar : Pass Request Path Descendant.Word :=
  introduce.chain release (fun _ _ _ _ => trivial)

def Derives (q : Request) (p : Path) (w : Descendant.Word) :=
  Domain q ∧ p.2.1.family = q.family ∧ Wins q p.1 p.2.1.token ∧
    Fate p.2.1 p.2.2 w

-- connects: Panini.Certified.Lineage | Panini.Certified.StemOptions | exact | Recover the original competitor and winning exception or surviving default, then apply lineage luk only to the actual outer suffix of this occurrence.
theorem exact (q : Request) (p : Path) (w : Descendant.Word) :
    (p,w) ∈ grammar.run q ↔ Derives q p w := by
  rw [grammar.checked]
  change (Domain q ∧ p.2.1.family = q.family ∧ Wins q p.1 p.2.1.token) ∧
    Fate p.2.1 p.2.2 w ↔ _
  simp only [Derives,and_assoc]

theorem outputs (q : Request) (w : Descendant.Word) :
    w ∈ grammar.outputs q ↔ ∃ p, Derives q p w := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,exact]
  simp

theorem productive (q : Request) : grammar.run q ≠ [] ↔ Domain q :=
  (grammar.productive q).symm

theorem continues {q : Request} {b : Token} {m : Stage}
    (h : (b,m) ∈ introduce.run q) :
    ∃ d w, ((b,m,d),w) ∈ grammar.run q :=
  introduce.continues release (fun _ _ _ _ => trivial) h

/-- Exactly one realization per distinct winning suffix. Search scans a
fixed pool once. Recursion in the phoneme analysis consumes a nonempty
prefix of the remaining list. All checks and traversals are total. -/
theorem bounded (q : Request) : (grammar.run q).length ≤ 14 := by
  have e : (effective q).length ≤ 14 := by
    simp only [effective]
    split
    · simp
    · exact Nat.le_trans (List.length_filter_le _ _) (by decide)
  have h (xs : List Stage) : (xs.flatMap release.outputs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [Pass.outputs,release,Nat.add_comm]
  have a : (grammar.outputs q).length ≤ 14 := by
    rw [grammar,Pass.outputs_chain,h]
    cases v : valid q <;> simp [Pass.outputs,introduce,v,e]
  simpa [Pass.outputs] using a

/-! ## Characterizing disappearance directly on the input

The ordinary iñ restored by 148 is a real potential target of 2.4.58.
Its two licensed histories both lack ñ. The one history with ñ in
that rule restores phak instead. This argument uses the actual history
in the alternatives, independently of how the list is searched.
-/

private theorem spared (q : Request) (t : Token) (x : Specific q t) :
    ¬ Drops ⟨q.family,t⟩ := by
  rintro ⟨_,n,h⟩
  change t = .an ∨ t = .inj at h
  change Nit q.family at n
  rcases h with rfl | rfl <;>
    simp [Specific,Lineage.Grsti,Token.text,insultSpec,regional,
      FeminineDerivations.Descent.Alternatives,Token.mark,Offer,attach] at x
  rcases x with ⟨_,_,_,_,_,⟨_,e⟩|⟨_,e⟩⟩ <;> simp [Nit,e] at n

private theorem plain {q : Request} {b : Token} (h : Earlier q b) :
    (b = .an ∨ b = .inj) ↔ ¬Dhak q ∧ ¬Phak q := by
  rcases h with ⟨d,rfl⟩ | ⟨d,⟨p,rfl⟩|⟨p,⟨_,rfl⟩|⟨_,rfl⟩⟩⟩ <;> simp_all

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.StemOptions | suppressed | Identify loss from the input alone. Even the ordinary iñ restored in the eligible Sauvīra histories is protected.
theorem suppressed {q : Request} {p : Path} {w : Descendant.Word}
    (h : (p,w) ∈ grammar.run q) :
    p.2.2 = true ↔ (¬∃ t, Specific q t) ∧ q.family.grade = .young ∧
      Nit q.family ∧ ¬Dhak q ∧ ¬Phak q := by
  obtain ⟨b,⟨f,t⟩,d⟩ := p
  obtain ⟨_,e,⟨a,r⟩,k,_⟩ := (exact _ _ _).mp h
  change f = q.family at e
  subst f
  change d = true ↔ _
  rw [k]
  change Specific q t ∨ ((¬∃ u, Specific q u) ∧ t = b) at r
  rcases r with r|⟨none,rfl⟩
  · exact iff_of_false (spared q t r) (fun h => h.1 ⟨t,r⟩)
  · simp only [Drops,none,not_false_eq_true,true_and,plain a]

/-! ## Recover the alternatives on a family name -/

/-- Read a marked affix from the full path even when it is later lost. -/
def Uses (q : Request) (t : Token) :=
  ∃ b d w, ((b,⟨q.family,t⟩,d),w) ∈ grammar.run q

theorem uses_iff (q : Request) (t : Token) :
    Uses q t ↔ Domain q ∧ ∃ b, Wins q b t := by
  constructor
  · rintro ⟨b,d,w,h⟩
    obtain ⟨v,_,k,_⟩ := (exact _ _ _).mp h
    exact ⟨v,b,k⟩
  · rintro ⟨v,b,h⟩
    exact ⟨b,continues ((introduce.checked _ _ _).mpr ⟨v,rfl,h⟩)⟩

private theorem exceptional (q : Request) (t : Token)
    (new : ¬ Earlier q t) :
    Uses q t ↔ Domain q ∧ Specific q t := by
  rw [uses_iff]
  constructor
  · rintro ⟨v,b,a,k|⟨_,rfl⟩⟩
    · exact ⟨v,k⟩
    · exact False.elim (new a)
  · rintro ⟨v,k⟩
    exact ⟨v,ordinary q,(ordinary_iff q v _).mp rfl,.inl k⟩

/-- Whole marked alternatives, independent of the order of enumeration.
A preceding constituent blocks the two extra alternatives of simple
kula exactly when it counts as a compound member. The two lexical
compounds keep kha alongside their own alternatives. -/
theorem family_options (q : Request) :
    (Uses q .kha ↔ Domain q ∧
      (Lineage.EndsKula (site q) ∨ q.family.stem = "mahākula" ∨ q.family.stem = "duṣkula")) ∧
    (Uses q .dhakanj ↔ Domain q ∧ Lineage.SimpleKula (site q)) ∧
    (Uses q .khanj ↔ Domain q ∧ q.family.stem = "mahākula") := by
  rw [exceptional q .kha (by simp [Earlier]),
      exceptional q .dhakanj (by simp [Earlier]),
      exceptional q .khanj (by simp [Earlier])]
  have absorb (a b c : Prop) : (a ∨ b) ∨ a ∨ c ↔ (a ∨ b) ∨ c := by
    simp [or_assoc,or_left_comm,or_comm]
  simp [Specific,Lineage.Grsti,Token.text,insultSpec,regional,
    FeminineDerivations.Descent.Alternatives,Token.mark,Offer,attach,Lineage.EndsKula,absorb]

/-! ## Computed contrasts on the complete run -/

private def inspect (q : Request) :=
  (grammar.run q).map fun r => (r.1.1,r.1.2.1.token,r.1.2.2)

private def basic (s : String) : Request := {family := {stem := s}}

private def lineage (s : String) (a : Affix) : Request :=
  {family := {stem := s,grade := .young,history := [⟨.gotra,.known a⟩]},
   sauvira := true, censure := true}

theorem kula_cut :
    inspect {basic "bahukula" with shape := .preposedAffix "bahuc" "kula"} =
      [(.inj,.yat,false),(.inj,.kha,false),(.inj,.dhakanj,false)] ∧
    inspect {basic "bahukula" with shape := .compound "bahu" "kula"} =
      [(.inj,.kha,false)] ∧
    inspect {basic "mahākula" with shape := .compound "mahā" "kula"} =
      [(.inj,.kha,false),(.inj,.anj,false),(.inj,.khanj,false)] ∧
    inspect {basic "duṣkula" with shape := .compound "duṣ" "kula"} =
      [(.inj,.dhak,false),(.inj,.kha,false)] ∧
    inspect {basic "duṣkula" with shape := .compound "mahā" "kula"} = [] := by decide

theorem class_readings :
    inspect {basic "kamaṇḍalu" with animal := true} = [(.an,.dhanj,false)] ∧
    inspect (basic "gṛṣṭi") = [(.dhak,.dhanj,false)] ∧
    inspect {basic "rājan" with expressed := .ksatriya} = [(.an,.yat,false)] ∧
    inspect (basic "rājan") = [(.an,.an,false)] ∧
    inspect {basic "kṣatra" with expressed := .ksatriya} = [(.inj,.gha,false)] ∧
    inspect (basic "kṣatra") = [(.inj,.inj,false)] := by decide

private def mother : Request :=
  {lineage "gārgī" .«yañ» with femaleEnding := some "ṅīp",woman := true,sauvira := false}

theorem feminine_override :
    inspect {basic "revatī" with femaleEnding := some "ṅīp",woman := true} =
      [(.dhak,.thak,false)] ∧
    inspect (basic "vṛkavañcin") = [(.an,.thak,false)] ∧
    inspect (basic "vṛkagrāha") = [(.inj,.thak,false)] ∧
    inspect mother = [(.dhak,.thak,false),(.dhak,.na,false)] ∧
    inspect {mother with censure := false} = [(.dhak,.dhak,false)] := by decide

theorem restored :
    inspect (lineage "bhāgavitti" .«iñ») = [(.phak,.phak,false),(.phak,.thak,false)] ∧
    inspect (lineage "tārṇabindava" .«aṇ») = [(.inj,.inj,false),(.inj,.thak,false)] ∧
    inspect (lineage "ākaśāpeya" .«ḍhak») = [(.inj,.inj,false),(.inj,.thak,false)] ∧
    inspect {lineage "bhāgavitti" .«iñ» with censure := false} = [(.phak,.phak,false)] ∧
    inspect {lineage "bhāgavitti" .«iñ» with family.history := []} = [] := by decide

theorem phi_contrast :
    inspect (lineage "yāmundāyani" .«phiñ») = [(.an,.thak,false),(.an,.cha,false)] ∧
    inspect {lineage "yāmundāyani" .«phiñ» with censure := false} = [(.an,.an,true)] ∧
    grammar.outputs {lineage "yāmundāyani" .«phiñ» with sauvira := false} =
      [⟨1,"yāmundāyani",[⟨.gotra,.known .«phiñ»⟩]⟩] ∧
    grammar.outputs {lineage "yāmundāyani" .«phiñ» with family.governor := 7} = [] := by decide

end Panini.Whole.KulaAfter
