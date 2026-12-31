import Panini.Whole.FamilyWomen
import Panini.Whole.KinName
import Panini.Whole.AgeStem

/-!
# From the formation of the parent to the stem of the descendant

Kāśikā, 4.1.92–95, 101, 113–115, 117 and 120–131
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
The Bālamanoramā also licenses dvaimātreya via the open śubhrādi class.
We add just that entry. The Nyāsa gives the spelling with mm.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.115.htm
For Atri over the sage rule, vuk before grading and the two readings of
kulaṭā (first Tattvabodhinī account), see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.122.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.125.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.127.htm

Scope is masculine stem formation after choosing derivation, with one
linked genitive per generation. The lists below fix the lexical senses.
Ṭāp histories require an actual winning AgeStem derivation and ā
coalescence on the same short-a stem. Other feminine citations are
lexical inputs. Only the given two gotra stems can be intermediates
for a young descendant. We verify the older source, grade, iñ and
spelling and identify the earlier child with the new parent.
No unrelated gaṇas, alternative sources of a feminine ending, extra
kulaṭā option, caṭaka supplements, accent or inflection are claimed.
The local IAST conventions for grading and the audible suffixes follow
B069, with -āyana for phak as in 122. The spelling is a restricted
renderer, not an independent general proof of phonology.
-/

namespace Panini.Whole.WomenAfter
open Certified Batch FamilyNames
open Lineage (Site Form)

/-! The two analyses of child lineage both come from the same value.
The lexical classes for 131 are historical readings of these citations.
Only on kulaṭā do we distinguish the two supplied contexts. -/

inductive Background where
  | lexical
  | formed (x : AgeStem.Input)
  | compound (first : First) (mother : Bool)
  | next (parent : Frame)

inductive Line where
  | vatsa | kasyapa | other
  deriving DecidableEq

structure Input where
  frame : Frame
  prior : Background := .lexical
  line : Line := .other
  breach : Bool := false

def lexical := ["bhrū","kalyāṇī","jaratī","bandhakī","godhā","śubhra",
  "vikarṇa","kuṣītaka","atri","udadhi"]

def feminine := ["dattā","śikṣitā","suparṇā","kulaṭā","caṭakā","kāṇā",
  "jyeṣṭhā","kaniṣṭhā","madhyamā"]

def prefixes := [First.numeral "dvi",.numeral "ṣaṇ",.other "sam",
  .other "bhadra",.other "su"]

def old (p : Frame) : Family := {toFrame := p, grade := .gotra}

def tapSeen (x : AgeStem.Input) :=
  (AgeStem.derive.outputs x).contains (AgeStem.visible x.word .tap)

def Tap (x : AgeStem.Input) := AgeStem.Scope x ∧
  ∃ e, AgeStem.Heard x e ∧ AgeStem.Wins x (AgeStem.stem x e) .tap

theorem tap_iff (x : AgeStem.Input) : tapSeen x = true ↔ Tap x := by
  rw [tapSeen,List.contains_iff_mem,AgeStem.observed]
  rfl

def merge : Sandhi.Window := ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩

def earlier (q : Input) : Bool :=
  let k := q.frame.stem
  match q.prior with
  | .lexical => lexical.contains k
  | .compound first mother => mother && prefixes.contains first && k == first.form ++ "mātṛ"
  | .formed x =>
      feminine.contains k && tapSeen x && B063.endsIn x.word 'a' &&
        Sandhi.homogeneous merge && k == String.mk (x.word.toList.dropLast ++ ['ā'])
  | .next p =>
      ["dakṣa","plakṣa"].contains p.stem && p.head == q.frame.source &&
        route .gotra ⟨old p,[.gotra]⟩ && shortA ⟨old p,attach (old p) .«iñ»⟩ &&
        k == FamilyWomen.stem (FamilyWomen.body (old p) .inj) .inj

def History (q : Input) : Prop :=
  let k := q.frame.stem
  match q.prior with
  | .lexical => k ∈ lexical
  | .compound first mother => mother = true ∧ first ∈ prefixes ∧ k = first.form ++ "mātṛ"
  | .formed x => k ∈ feminine ∧ Tap x ∧ Feminines.Ends {word := x.word} 'a' ∧
      k.toList = x.word.toList.dropLast ++ ['ā']
  | .next p => p.stem ∈ ["dakṣa","plakṣa"] ∧ p.head = q.frame.source ∧
      oneGotra ⟨old p,[.gotra]⟩ ∧ shortReading ⟨old p,attach (old p) .«iñ»⟩ ∧
      FamilyWomen.Spells (old p) .inj k

theorem earlier_iff (q : Input) : earlier q = true ↔ History q := by
  have coalesces : Sandhi.homogeneous merge = true := by
    rw [Sandhi.exactHomogeneous.iff_spec]
    exact ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have text (k : String) (xs : List Char) : k = String.mk xs ↔ k.toList = xs := by
    cases k
    simp
  cases h : q.prior with
  | formed x =>
      have last : B063.endsIn x.word 'a' = true ↔ Feminines.Ends {word := x.word} 'a' :=
        Feminines.ends_iff {word := x.word} _
      simp only [earlier,History,h,Bool.and_eq_true,List.contains_iff_mem,tap_iff,last,
        coalesces,true_and,and_assoc,beq_iff_eq,text]
  | _ => simp [earlier,History,h,exactOne.iff_spec,exactShortA.iff_spec,
        FamilyWomen.spelling_iff,and_assoc]

def valid (q : Input) := earlier q &&
  interpret ⟨q.frame,.authorize q.frame.source q.frame.stem⟩

def Valid (q : Input) := History q ∧ Descent q.frame

theorem valid_iff (q : Input) : valid q = true ↔ Valid q := by
  simp [valid,Valid,earlier_iff,exactDescent.iff_spec,meaning]

/-- No ai or au occurs in the admissible genitives. Only vowel nuclei
and the terminal i are inspected, so consonant clusters and aspirates
can be stored one code point per slot. -/
def scan (k : String) : List Lineage.Sound :=
  k.toList.map fun c => if "aāiīuūṛṝḷeo".toList.contains c then
    .vowel (String.singleton c) else .consonant (String.singleton c)

def site (q : Input) : Site :=
  let k := q.frame.stem
  {frame := q.frame, sounds := scan k
   origin := match q.prior with
     | .formed _ => .feminine "ṭāp"
     | .next _ => .patronymic "iñ"
     | _ => .simple
   clanOfChild := if q.line == .kasyapa then .kasyapa else .other
   femaleSource := ["kāṇā","kulaṭā"].contains k
   missingLimb := k == "kāṇā"
   breach := k == "kulaṭā" && q.breach}

def family (q : Input) : Family :=
  {toFrame := q.frame
   grade := match q.prior with | .next _ => .young | _ => .general
   history := match q.prior with | .next _ => [⟨.gotra,.known .«iñ»⟩] | _ => []
   clan := if q.line == .vatsa then .vatsa else .other}

def asName (q : Input) : FamilyNames.Name :=
  {FamilyWomen.asName (family q) with
    ending := match q.prior with | .formed _ => .feminine "ṭāp" | _ => .basic}

def asCompound (q : Input) : Compound :=
  match q.prior with
  | .compound first mother => ⟨family q,first,"mātṛ",mother⟩
  | _ => ⟨family q,.other "","",false⟩

def asOrigin (q : Input) : FamilyNames.Origin :=
  ⟨family q,q.frame.stem == "atri",.other⟩

abbrev Row := Nat × Form

def atSource (q : Input) (base suffix : String) : Row := (q.frame.source,base,suffix)

def plain (q : Input) (suffix : String) : Row := atSource q q.frame.stem suffix

def ut (q : Input) := replaceR q.frame.stem

def maternalSite (q : Input) : FamilyNames.Query Compound Proposal :=
  ⟨asCompound q,.attach q.frame.source (ut q) (.known .«aṇ»)⟩

def trial (q : Input) (r : Row) : Lineage.Query := ⟨site q,r.1,r.2⟩

/-! All lists are queried on the same occurrence. The first group
changes the body or introduces a replacement or a choice of its own.
It must suppress even a two-vowel grant such as the one on jyeṣṭhā.
The two extra suffixes on godhā are instead cumulative with śubhrādi. -/

def edits (q : Input) : List Row :=
  let s := site q
  Lineage.generate Lineage.brow s ++
  Lineage.generate (Lineage.update Lineage.kalyani Lineage.withIn "ḍhak") s ++
  Lineage.generate Lineage.kulata s ++
  Lineage.generate (Lineage.attach (Lineage.fromKeys ["caṭakā"] ["airak"])) s ++
  Lineage.generate (Lineage.attach Lineage.ksudra) s

open Lineage (Permits Grant)

def Edited (q : Input) (r : Row) : Prop :=
  let a := trial q r
  Permits (fun s f => s.frame.stem = "bhrū" ∧ f = ("bhrūv","ḍhak")) a ∨
  Permits (fun s f => s.frame.stem ∈ Lineage.kalyani ∧
    Lineage.InPlace s.frame.stem f.1 ∧ f.2 = "ḍhak") a ∨
  Permits Lineage.KulataSpec a ∨
  Grant (fun s b => s.frame.stem = "caṭakā" ∧ b = "airak") a ∨
  Grant (fun s b => s.femaleSource = true ∧ (s.missingLimb = true ∨ s.breach = true) ∧
    (b = "ḍhak" ∨ b = "ḍhrak")) a

private theorem generates (p : Lineage.Plan) (q : Input) (r : Row) :
    r ∈ Lineage.generate p (site q) ↔ Lineage.run p (trial q r) = true := by
  simp [Lineage.run,trial]

private theorem offers (p : Lineage.Choices) (q : Input) (r : Row) :
    r ∈ Lineage.generate (Lineage.attach p) (site q) ↔ Lineage.offer p (trial q r) = true :=
  generates _ _ _

theorem edits_iff (q : Input) (r : Row) : r ∈ edits q ↔ Edited q r := by
  simp only [edits,List.mem_append,offers]
  simp only [generates,Lineage.exactBrow.iff_spec,Lineage.exactKalyani.iff_spec,
    Lineage.exactKulata.iff_spec,Lineage.exactSparrow.iff_spec,Lineage.exactKsudra.iff_spec,
    Edited,or_assoc]

def special (q : Input) : List Row :=
  let s := site q
  (if maternal (maternalSite q) then [atSource q (ut q) "aṇ"] else []) ++
  Lineage.generate (Lineage.attach Lineage.fromWomen) s ++
  Lineage.generate (Lineage.attach Lineage.shortI) s ++
  Lineage.generate (Lineage.attach (Lineage.fromSubhra ["dvimātṛ"])) s ++
  Lineage.generate (Lineage.attach Lineage.kasyapa) s ++
  Lineage.generate (Lineage.attach (Lineage.fromKeys ["godhā"] ["ḍhrak"])) s ++
  Lineage.generate (Lineage.attach (Lineage.fromKeys ["godhā"] ["ārak"])) s

def Special (q : Input) (r : Row) : Prop :=
  let a := trial q r
  (maternalReading (maternalSite q) ∧ r = atSource q (ut q) "aṇ") ∨
  Grant Lineage.Women a ∨ Grant Lineage.ShortISpec a ∨
  Grant (Lineage.SubhraSpec ["dvimātṛ"]) a ∨
  Grant (fun s b => (s.frame.stem = "vikarṇa" ∨ s.frame.stem = "kuṣītaka") ∧
    s.clanOfChild = .kasyapa ∧ b = "ḍhak") a ∨
  Grant (fun s b => s.frame.stem = "godhā" ∧ b = "ḍhrak") a ∨
  Grant (fun s b => s.frame.stem = "godhā" ∧ b = "ārak") a

theorem special_iff (q : Input) (r : Row) : r ∈ special q ↔ Special q r := by
  have lexicalGrant := Lineage.exactSubhra.iff_spec ⟨trial q r,["dvimātṛ"]⟩
  change Lineage.offer (Lineage.fromSubhra ["dvimātṛ"]) (trial q r) = true ↔
    Grant (Lineage.SubhraSpec ["dvimātṛ"]) (trial q r) at lexicalGrant
  simp only [special,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,offers,
    exactMother.iff_spec,Lineage.exactWomen.iff_spec,Lineage.exactShortI.iff_spec,
    lexicalGrant,Lineage.exactKasyapa.iff_spec,Lineage.exactGodha.iff_spec,
    Lineage.exactArak.iff_spec,Special,or_assoc]


/-! Baseline contenders on this same source. The name and sage
awards and the earlier Vatsa prescription all offer aṇ. The ṭāp
award is independently tried with 113's restriction. Ordinary iñ
is considered only after these more specific prescriptions. -/

def priorAn (q : Input) : Bool :=
  let a := attach (family q) .«aṇ»
  nameStep ⟨asName q,a⟩ || originStep ⟨asOrigin q,a⟩ || laterPairs ⟨family q,a⟩

def PriorAn (q : Input) : Prop :=
  let a := attach (family q) .«aṇ»
  nameReading ⟨asName q,a⟩ ∨ originReading ⟨asOrigin q,a⟩ ∨ pairReading ⟨family q,a⟩

def oldGrants (q : Input) : List Row :=
  let f := family q
  (if laterPhak ⟨f,attach f .phak⟩ then [plain q "phak"] else []) ++
  (if priorAn q then [plain q "aṇ"] else []) ++
  (if marked ⟨asName q,attach f .«ḍhak»⟩ then [plain q "ḍhak"] else [])

def Prior (q : Input) (r : Row) : Prop :=
  let f := family q
  (laterReading ⟨f,attach f .phak⟩ ∧ r = plain q "phak") ∨
  (PriorAn q ∧ r = plain q "aṇ") ∨
  (markedReading ⟨asName q,attach f .«ḍhak»⟩ ∧ r = plain q "ḍhak")

theorem old_iff (q : Input) (r : Row) : r ∈ oldGrants q ↔ Prior q r := by
  simp only [oldGrants,Prior,priorAn,PriorAn,List.mem_append,List.mem_ite_nil_right,
    List.mem_singleton,Bool.or_eq_true,exactLaterPhak.iff_spec,exactName.iff_spec,
    exactOrigin.iff_spec,exactLaterPairs.iff_spec,exactMarked.iff_spec,or_assoc]

def regular (q : Input) : List Row :=
  if shortA ⟨family q,attach (family q) .«iñ»⟩ then [plain q "iñ"] else []

def Short (q : Input) (r : Row) : Prop :=
  shortReading ⟨family q,attach (family q) .«iñ»⟩ ∧ r = plain q "iñ"

def prefer (xs ys : List Row) := if xs.isEmpty then ys else xs

def Priority (P Q : Row → Prop) (r : Row) : Prop :=
  P r ∨ ((∀ t, ¬ P t) ∧ Q r)

private theorem priority_iff {xs ys : List Row} {P Q : Row → Prop}
    (left : ∀ r, r ∈ xs ↔ P r) (right : ∀ r, r ∈ ys ↔ Q r) (r : Row) :
    r ∈ prefer xs ys ↔ Priority P Q r := by
  cases xs with
  | nil =>
    have no : ∀ t, ¬ P t := fun t h => List.not_mem_nil ((left t).mpr h)
    simp [prefer,Priority,no,right]
  | cons a xs =>
    have yes := (left a).mp (List.mem_cons_self ..)
    have n : ¬ (∀ t, ¬ P t) := fun h => h a yes
    rw [prefer,if_neg (by simp),left]
    simp only [Priority,n,false_and,or_false]

def proposals (q : Input) :=
  prefer (edits q) (prefer (special q) (prefer (oldGrants q) (regular q)))

def Effective (q : Input) :=
  Priority (Edited q) (Priority (Special q) (Priority (Prior q) (Short q)))

theorem proposals_iff (q : Input) (r : Row) : r ∈ proposals q ↔ Effective q r := by
  apply priority_iff (edits_iff q)
  apply priority_iff (special_iff q)
  apply priority_iff (old_iff q)
  intro t
  simp only [regular,List.mem_ite_nil_right,List.mem_singleton,exactShortA.iff_spec,Short]

def eligibleMarks := ["aṇ","iñ","phak","ḍhak","ḍhrak","ārak","airak"]

def Located (q : Input) (r : Row) :=
  r.1 = q.frame.source ∧ r.2.2 ∈ eligibleMarks

theorem located {q : Input} {r : Row} (h : Effective q r) : Located q r := by
  rcases h with e | ⟨_,s | ⟨_,p | ⟨_,n⟩⟩⟩
  · rcases e with e|e|e|e|e
    · refine ⟨e.2.1,?_⟩
      have b : r.2 = ("bhrūv","ḍhak") := e.2.2.2
      rw [b]
      decide
    · refine ⟨e.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := e.2.2.2.2
      rw [b]
      decide
    · refine ⟨e.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := e.2.2.2.2.1
      rw [b]
      decide
    · refine ⟨e.2.1,?_⟩
      have b : r.2.2 = "airak" := e.2.2.2.2
      rw [b]
      decide
    · refine ⟨e.2.1,?_⟩
      have b : r.2.2 = "ḍhak" ∨ r.2.2 = "ḍhrak" := e.2.2.2.2.2
      rcases b with b|b <;> rw [b] <;> decide
  · rcases s with ⟨_,rfl⟩|s|s|s|s|s|s
    · exact ⟨rfl,by simp [atSource,plain,eligibleMarks]⟩
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := s.2.2.2.2.2
      rw [b]
      decide
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := s.2.2.2.2.2.2.2
      rw [b]
      decide
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := s.2.2.2.2
      rw [b]
      decide
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ḍhak" := s.2.2.2.2.2
      rw [b]
      decide
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ḍhrak" := s.2.2.2.2
      rw [b]
      decide
    · refine ⟨s.2.1,?_⟩
      have b : r.2.2 = "ārak" := s.2.2.2.2
      rw [b]
      decide
  · rcases p with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨rfl,by simp [atSource,plain,eligibleMarks]⟩
  · rw [n.2]
    exact ⟨rfl,by simp [atSource,plain,eligibleMarks]⟩

/-- The test for an ordinary aṇ is made on the *surviving* proposals
at the authorized occurrence. It is independent of the edited aṇ
of 115 and of the aṇ supplied by a competing proper name. -/
theorem ordinary_iff {q : Input} (d : Descent q.frame) :
    KinName.ordinary q.frame (proposals q) = true ↔ ∀ r, ¬ Effective q r := by
  rw [KinName.ordinary_iff _ d]
  constructor
  · rintro h ⟨i,m⟩ k
    have e : i = q.frame.source := (located k).1
    subst i
    exact h m ((proposals_iff _ _).mpr k)
  · exact fun h m u => h _ ((proposals_iff _ _).mp u)

def select (q : Input) : List Row :=
  if valid q then
    if KinName.ordinary q.frame (proposals q) then [plain q "aṇ"] else proposals q
  else []

def Wins (q : Input) (r : Row) : Prop :=
  Valid q ∧ (Effective q r ∨ ((∀ s, ¬ Effective q s) ∧ r = plain q "aṇ"))

theorem select_iff (q : Input) (r : Row) : r ∈ select q ↔ Wins q r := by
  rw [select,List.mem_ite_nil_right,valid_iff,Wins]
  refine and_congr_right fun h => ?_
  split
  · next k =>
    have n := (ordinary_iff h.2).mp k
    rw [List.mem_singleton]
    exact ⟨fun e => .inr ⟨n,e⟩,fun e => (e.resolve_left (n r)).2⟩
  · next k =>
    have n := mt (ordinary_iff h.2).mpr k
    simp only [proposals_iff,n,false_and,or_false]

theorem progress (q : Input) : Valid q ↔ ∃ i m, Wins q (i,m) := by
  constructor
  · intro v
    by_cases e : ∃ r, Effective q r
    · obtain ⟨⟨i,m⟩,h⟩ := e
      exact ⟨i,m,v,.inl h⟩
    · exact ⟨_,_,v,.inr ⟨fun s h => e ⟨s,h⟩,rfl⟩⟩
  · rintro ⟨_,_,v,_⟩
    exact v

def choose : Pass Input Nat Form where
  accepts := Valid
  allows q i m := Wins q (i,m)
  run := select
  checked q i m := select_iff q (i,m)
  progress := progress


/-! The actual post-replacement left side enters grading. Thus the
v and n survive, and the unaltered ṛ of dvimātṛ is treated differently
from the r following the u of dvimātur. -/

def exposed : String → String
  | "ḍhak" => "eya"
  | "ḍhrak" => "era"
  | "ārak" => "āra"
  | "airak" => "aira"
  | "phak" => "āyaṇa"
  | "iñ" => "i"
  | _ => "a"

def Expansion (a e : String) : Prop :=
  (a,e) ∈ [("ḍhak","eya"),("ḍhrak","era"),("ārak","āra"),
    ("airak","aira"),("phak","āyaṇa"),("iñ","i"),("aṇ","a")]

theorem expansion_iff (a e : String) :
    a ∈ eligibleMarks ∧ e = exposed a ↔ Expansion a e := by
  constructor
  · rintro ⟨h,rfl⟩
    simp only [eligibleMarks,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Expansion <;> decide
  · intro h
    simp only [Expansion,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      decide

def weak := ['a','ā','i','ī']

def junction (k : String) : List Char :=
  let xs := k.toList
  if xs.getLast? == some 'ṛ' then xs.dropLast ++ ['r']
  else if weak.contains (xs.getLast?.getD ' ') then xs.dropLast else xs

def Contact (k : String) (ys : List Char) : Prop :=
  (k.toList.getLast? = some 'ṛ' ∧ ys = k.toList.dropLast ++ ['r']) ∨
  ((k.toList.getLast?.getD ' ') ∈ weak ∧ ys = k.toList.dropLast) ∨
  (k.toList.getLast? ≠ some 'ṛ' ∧ (k.toList.getLast?.getD ' ') ∉ weak ∧ ys = k.toList)

theorem junction_iff (k : String) (ys : List Char) : ys = junction k ↔ Contact k ys := by
  by_cases r : k.data.getLast? = some 'ṛ'
  · simp [junction,Contact,r,weak]
  by_cases w : k.data.getLast?.getD ' ' ∈ weak <;>
    simp [junction,Contact,r,w]

def Spells (m : Form) (e word : String) :=
  Expansion m.2 e ∧ ∃ ys, Contact m.1 ys ∧ word = String.mk (B069.strengthen ys) ++ e

def emit (m : Form) : List (String × String) :=
  if eligibleMarks.contains m.2 then
    let e := exposed m.2
    [(e,String.mk (B069.strengthen (junction m.1)) ++ e)]
  else []

theorem emit_iff (m : Form) (e w : String) : (e,w) ∈ emit m ↔ Spells m e w := by
  simp only [emit,List.mem_ite_nil_right,List.contains_iff_mem,List.mem_singleton,
    Prod.mk.injEq,Spells,← expansion_iff,← junction_iff,exists_eq_left,and_assoc]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a,rfl,rfl⟩

def writeStem : Pass Form String String where
  accepts m := m.2 ∈ eligibleMarks
  allows := Spells
  run := emit
  checked := emit_iff
  progress m := by
    constructor
    · intro a
      exact ⟨exposed m.2,_,(expansion_iff ..).mp ⟨a,rfl⟩,junction m.1,
        (junction_iff ..).mp rfl,rfl⟩
    · rintro ⟨e,_,h,_⟩
      exact ((expansion_iff m.2 e).mpr h).1

theorem ready : choose.Feeds writeStem := by
  intro q i m h
  rcases h.2 with s|⟨_,e⟩
  · exact (located s).2
  · have k : m = (q.frame.stem,"aṇ") := (Prod.mk.inj e).2
    subst m
    change "aṇ" ∈ eligibleMarks
    decide

abbrev Trace := Nat × Form × String
def grammar : Pass Input Trace String := choose.chain writeStem ready

def Derives (q : Input) (t : Trace) (w : String) : Prop :=
  Wins q (t.1,t.2.1) ∧ Spells t.2.1 t.2.2 w

-- connects: Panini.Whole.AgeStem | Panini.Certified.Lineage | complete | A previously licensed feminine stem and the same source's segmented vowels feed the lexical overrides, optional edits and actual exponent.
-- connects: Panini.Certified.FamilyNames | Panini.Whole.KinName | complete | Maternal substitution, young iñ history and competing marked offers displace ordinary aṇ at the shared occurrence before spelling.
theorem complete (q : Input) (t : Trace) (w : String) :
    (t,w) ∈ grammar.run q ↔ Derives q t w := grammar.checked q t w

theorem outputs (q : Input) (w : String) :
    w ∈ grammar.outputs q ↔ ∃ t, Derives q t w := grammar.realizes q w

theorem productive (q : Input) : grammar.run q ≠ [] ↔ Valid q :=
  (grammar.productive q).symm

theorem survives (q : Input) (i : Nat) (m : Form) :
    Wins q (i,m) ↔ ∃ e w, ((i,m,e),w) ∈ grammar.run q := by
  constructor
  · exact fun h => choose.continues writeStem ready ((select_iff ..).mpr h)
  · rintro ⟨e,w,h⟩
    exact ((complete ..).mp h).1


/-! The stages are acyclic. AgeStem is queried once on a formed
source. Each tier consists of fixed families of total list operations
and the spelling pass scans finite strings. Seven bounds even the
unsimplified cumulative proposals of either large tier. -/

private theorem plan_bound (p : Lineage.Plan) (s : Site) (n : Nat)
    (h : (p s).length ≤ n) : (Lineage.generate p s).length ≤ n := by
  unfold Lineage.generate
  split
  · simpa only [List.length_map] using h
  · exact Nat.zero_le _

private theorem choices_bound (p : Lineage.Choices) (s : Site) (n : Nat)
    (h : (p s).length ≤ n) : (Lineage.generate (Lineage.attach p) s).length ≤ n :=
  plan_bound _ _ _ (by simpa only [Lineage.attach,List.length_map] using h)

private theorem single (s : Site) (ks : List String) (f : String → String) :
    (Lineage.update ks f "ḍhak" s).length ≤ 1 := by
  simp only [Lineage.update]
  split <;> simp

private theorem one (b : Bool) (a : String) :
    (Lineage.whenTrue b [a]).length ≤ 1 := by cases b <;> simp [Lineage.whenTrue]

theorem edits_bound (q : Input) : (edits q).length ≤ 7 := by
  let s := site q
  have a := plan_bound Lineage.brow s 1 (single s _ _)
  have b := plan_bound (Lineage.update Lineage.kalyani Lineage.withIn "ḍhak") s 1
    (single s _ _)
  have c := plan_bound Lineage.kulata s 2 (by
    unfold Lineage.kulata
    split
    · simp
    rw [List.length_append]
    have h := single s ["kulaṭā"] Lineage.withIn
    have i := single s ["kulaṭā"] id
    omega)
  have d := choices_bound (Lineage.fromKeys ["caṭakā"] ["airak"]) s 1 (one _ _)
  have e := choices_bound Lineage.ksudra s 2 (by
    simp only [Lineage.ksudra,Lineage.whenTrue]
    split <;> simp)
  dsimp only [s] at a b c d e
  simp only [edits,List.length_append]
  omega

theorem special_bound (q : Input) : (special q).length ≤ 7 := by
  let s := site q
  have a : (if maternal (maternalSite q) then [atSource q (ut q) "aṇ"] else []).length ≤ 1 := by
    split <;> simp
  have b := choices_bound Lineage.fromWomen s 1 (one _ _)
  have c := choices_bound Lineage.shortI s 1 (one _ _)
  have d := choices_bound (Lineage.fromSubhra ["dvimātṛ"]) s 1 (one _ _)
  have e := choices_bound Lineage.kasyapa s 1 (one _ _)
  have f := choices_bound (Lineage.fromKeys ["godhā"] ["ḍhrak"]) s 1 (one _ _)
  have g := choices_bound (Lineage.fromKeys ["godhā"] ["ārak"]) s 1 (one _ _)
  dsimp only [s] at b c d e f g
  simp only [special,List.length_append]
  omega

private theorem prefer_bound {xs ys : List Row} (a : xs.length ≤ 7) (b : ys.length ≤ 7) :
    (prefer xs ys).length ≤ 7 := by unfold prefer; split <;> assumption

theorem select_bound (q : Input) : (select q).length ≤ 7 := by
  unfold select
  split
  · split
    · simp
    apply prefer_bound (edits_bound q)
    apply prefer_bound (special_bound q)
    apply prefer_bound
    · simp only [oldGrants,List.length_append]
      split <;> split <;> split <;> simp
    · unfold regular
      split <;> simp
  · decide

theorem bounded (q : Input) : (grammar.run q).length ≤ 7 := by
  have h (ms : List Form) :
      (ms.flatMap writeStem.outputs).length ≤ ms.length := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      have a : (writeStem.outputs m).length ≤ 1 := by
        simp only [Pass.outputs,List.length_map,writeStem,emit]
        split <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have b : (grammar.outputs q).length ≤ 7 := by
    rw [grammar,Pass.outputs_chain]
    exact Nat.le_trans (h _) (by simpa only [Pass.outputs,List.length_map,choose] using select_bound q)
  simpa only [Pass.outputs,List.length_map] using b


/-! Reading back an iñ history. Even when the two-vowel and final-i
tests both hold, no winning path from that history can use 122. -/

-- connects: Panini.Whole.FamilyWomen | Panini.Certified.Lineage | previous | Recover the earlier short-a source and iñ spelling from any complete young path and exclude the apparently matching short-i grant.
theorem previous {q : Input} {p : Frame} {t : Trace} {w : String}
    (fromOld : q.prior = .next p) (run : (t,w) ∈ grammar.run q) :
    p.head = q.frame.source ∧ oneGotra ⟨old p,[.gotra]⟩ ∧
    shortReading ⟨old p,attach (old p) .«iñ»⟩ ∧
    FamilyWomen.Spells (old p) .inj q.frame.stem ∧
    (∀ r, ¬ Grant Lineage.ShortISpec (trial q r)) ∧
    laterReading ⟨family q,attach (family q) .phak⟩ := by
  have h := ((complete ..).mp run).1.1
  have hist := h.1
  simp only [History,fromOld] at hist
  refine ⟨hist.2.1,hist.2.2.1,hist.2.2.2.1,hist.2.2.2.2,?_,?_⟩
  · intro r g
    apply g.2.2.2.2.2.1
    simp only [trial,site,fromOld]
  · simp [laterReading,family,fromOld,h.2,Offer]

private def basic (k : String) : Input := {frame := {stem := k}}

private def formed (k b : String) : Input :=
  {frame := {stem := k}, prior := .formed {word := b, school := some false}}

private def mother (f : First) : Input :=
  {frame := {stem := f.form ++ "mātṛ"}, prior := .compound f true}

private def child : Input :=
  {frame := {stem := "dākṣi",source := 2,head := 3,governor := 3,analysis := [2,3]}
   prior := .next {stem := "dakṣa"}}

theorem mothers :
    grammar.outputs (mother (.numeral "dvi")) = ["dvaimātura","dvaimātreya"] ∧
    grammar.outputs (mother (.numeral "ṣaṇ")) = ["ṣāṇmātura"] ∧
    grammar.outputs (mother (.other "sam")) = ["sāmmātura"] ∧
    grammar.outputs (mother (.other "bhadra")) = ["bhādramātura"] ∧
    grammar.outputs (mother (.other "su")) = ["saumātra"] := by decide

theorem histories :
    grammar.outputs (formed "dattā" "datta") = ["dātteya"] ∧
    grammar.outputs (formed "śikṣitā" "śikṣita") = ["śaikṣita"] ∧
    grammar.outputs (formed "suparṇā" "suparṇa") = ["sauparṇeya"] ∧
    grammar.outputs (basic "atri") = ["ātreya"] ∧
    grammar.outputs (basic "udadhi") = ["audadha"] ∧
    grammar.run child = [((2,("dākṣi","phak"),"āyaṇa"),"dākṣāyaṇa")] := by decide

theorem lineages :
    grammar.outputs {basic "vikarṇa" with line := .kasyapa} = ["vaikarṇeya"] ∧
    grammar.outputs {basic "vikarṇa" with line := .vatsa} = ["vaikarṇa"] ∧
    grammar.outputs (basic "vikarṇa") = ["vaikarṇi"] ∧
    grammar.outputs {basic "kuṣītaka" with line := .kasyapa} = ["kauṣītakeya"] ∧
    grammar.outputs (basic "śubhra") = ["śaubhreya"] := by decide

theorem lexicalEdits :
    grammar.outputs (basic "bhrū") = ["bhrauveya"] ∧
    grammar.outputs (basic "kalyāṇī") = ["kālyāṇineya"] ∧
    grammar.outputs (formed "jyeṣṭhā" "jyeṣṭha") = ["jyaiṣṭhineya"] ∧
    grammar.outputs (formed "caṭakā" "caṭaka") = ["cāṭakaira"] ∧
    grammar.outputs (basic "godhā") = ["gaudheya","gaudhera","gaudhāra"] := by decide

theorem readings :
    grammar.outputs (formed "kulaṭā" "kulaṭa") = ["kaulaṭineya","kaulaṭeya"] ∧
    grammar.outputs {formed "kulaṭā" "kulaṭa" with breach := true} =
      ["kaulaṭera","kaulaṭeya"] ∧
    grammar.outputs (formed "kāṇā" "kāṇa") = ["kāṇera","kāṇeya"] := by decide

theorem controls :
    grammar.outputs {mother (.numeral "dvi") with prior := .compound (.numeral "dvi") false} = [] ∧
    grammar.outputs {mother (.numeral "dvi") with frame.stem := "trimātṛ"} = [] ∧
    grammar.outputs (formed "dattā" "dattaḥ") = [] ∧
    grammar.outputs {formed "dattā" "datta" with
      prior := .formed {word := "datta",gender := .masculine}} = [] ∧
    grammar.outputs {child with prior := .next {stem := "dakṣa",governor := 7}} = [] ∧
    grammar.outputs {child with prior := .next {stem := "plakṣa"}} = [] ∧
    grammar.outputs {child with frame.governor := 2} = [] ∧
    grammar.outputs {basic "godhā" with frame.sense := .possession} = [] := by decide

end Panini.Whole.WomenAfter
