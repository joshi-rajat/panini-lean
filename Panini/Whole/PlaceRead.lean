import Panini.Whole.CityTone
import Panini.Whole.VrddhiStem
import Panini.Whole.Nominal

/-!
# From the accent of a place name to a declined local adjective

CityTone stops at the source contour and the marked śaiṣika suffix.
Here the very same token supplies the host for the grade, the marker
and the body. In particular vuñ gives aka, while añ and aṇ yield the
same unaccented segment. The locative of the village is a *source*.
The freshly derived adjective has its own case and cardinality.

The Kāśikā on 4.2.109 gives śaivapuram, the Bālamanoramā there
explains tatra bhavam, and the Tattvabodhinī explains the absence
of vuñ. The Kāśikā on 4.2.122 gives nāndīpurakaḥ and kāntīpurakaḥ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

Assume CityTone's analyzed non-directional genitive compounds naming
villages, in the local residual reading, with ordinary first-vowel
placement and no competing lexical edits. Take the standard nasal
glide of vuñ. The exposed exponent is vowel-initial and the stem
has the ordinary bha treatment. No eastern directional compound,
accent of the derivative, feminine suffix, case assignment from
syntax or external junction is modeled. Use Nominal's ordinary
masculine or neuter short-a paradigm at pause. Geography, the parse,
agreement features and applicability of this regular domain are
supplied. Varying them in controls does not assert attestation.
-/

namespace Panini.Whole.PlaceRead

open Batch Certified Grammar
open VrddhiStem (Focus Fits seek)
open VerbAlternation (Text)
open Integration.Nasal (spell)

inductive Suffix where | an | anj | vunj
  deriving DecidableEq

def plan : Suffix → NorthPlace.Plan
  | .an => .plain "aṇ"
  | .anj => .plain "añ"
  | .vunj => .plain "vuñ"

def parse (a : NorthPlace.Plan) : Option Suffix :=
  if a = plan .vunj then some .vunj else
  if a = plan .anj then some .anj else
  if a = plan .an then some .an else none

theorem parse_iff (a : NorthPlace.Plan) (s : Suffix) : parse a = some s ↔ a = plan s := by
  unfold parse
  split
  · subst a
    cases s <;> decide
  split
  · subst a
    cases s <;> decide
  split
  · subst a
    cases s <;> decide
  · cases s <;> simp_all

def citation : Suffix → Text
  | .an => ['a','R']
  | .anj => ['a','Y']
  | .vunj => ['v','u','Y']

def residue (s : Suffix) := (KinName.release (citation s)).1
def signs (s : Suffix) : List VerbAlternation.Mark :=
  (KinName.release (citation s)).2.filterMap fun c =>
    match c with
    | 'Y' => some .ny
    | 'R' => some .nn
    | _ => none

def replacement (s : Suffix) (e : Text) : EndingChanges.Glide :=
  ⟨.otherAffix, residue s, if s = .vunj then [0] else [], e⟩

def exponent (s : Suffix) : Text :=
  if EndingChanges.glideRun (replacement s ['a','k','a']) then ['a','k','a'] else residue s

def Exposed (s : Suffix) (e : Text) :=
  EndingChanges.YuVu (replacement s e) ∨
    (¬ ∃ t, EndingChanges.YuVu (replacement s t)) ∧ e = residue s

theorem exposed_iff (s : Suffix) (e : Text) : Exposed s e ↔ e = exponent s := by
  have r : residue s = if s = .vunj then ['v','u'] else ['a'] := by cases s <;> rfl
  have test (t : Text) : EndingChanges.YuVu (replacement s t) ↔
      s = .vunj ∧ t = ['a','k','a'] := by
    simp only [EndingChanges.YuVu,replacement,r]
    by_cases h : s = .vunj <;> simp [h]
  simp only [Exposed,exponent,EndingChanges.exactYuVu.iff_spec,test]
  by_cases h : s = .vunj <;> simp [h]

def gradeSite (s : Suffix) (p : Focus) (e z : Text) :=
  VrddhiStem.probe (signs s) e p z

theorem grade_iff (s : Suffix) (cs : Text) (p : Focus) (e z : Text) :
    cs = p.word ∧ VerbAlternation.Initial (gradeSite s p e z) ↔
      seek cs = some p ∧ z = p.change := by
  have marked : VerbAlternation.Marked (gradeSite s p e z).a := by
    change VerbAlternation.Mark.ny ∈ signs s ∨ VerbAlternation.Mark.nn ∈ signs s
    cases s <;> decide
  have cls : (gradeSite s p e z).a.cls = .taddhita := rfl
  rw [VerbAlternation.Initial, and_iff_right cls, and_iff_right marked,
    VerbAlternation.First, ← VerbAlternation.raiseSite_iff, VrddhiStem.seek_iff]
  simp [Fits,gradeSite,VrddhiStem.probe,VerbAlternation.raiseSite,Focus.change,and_assoc]

/-- The first spelling is SLP1, the second IAST. The same sequence
of phones must account for the entire result, including the suffix. -/
def Formation (y : CityTone.Output) (stem : String) :=
  ∃ s p e z b xs, y.2.2.2 = plan s ∧ Exposed s e ∧
    (y.2.2.1.data = Focus.word p ∧ VerbAlternation.Initial (gradeSite s p e z)) ∧
    VrddhiStem.Contact z b ∧ Phonemes.slp xs = String.mk (b ++ e) ∧ stem = spell xs

def build (y : CityTone.Output) : Option String := do
  let s ← parse y.2.2.2
  let p ← seek y.2.2.1.data
  let e := exponent s
  let xs ← Phonemes.readSLP? ⟨VrddhiStem.clip p.change e ++ e⟩
  return spell xs

-- connects: Panini.Whole.VrddhiStem | Panini.Certified.EndingChanges | build_iff | Apply the first-vowel search and bha cut to the host of the chosen place suffix with its own exposed exponent.
theorem build_iff (y : CityTone.Output) (stem : String) :
    build y = some stem ↔ Formation y stem := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
    Option.some.injEq,parse_iff,Phonemes.readSLP_iff,Formation,exposed_iff,grade_iff]
  constructor
  · rintro ⟨s,h,p,k,xs,b,rfl⟩
    exact ⟨s,p,_,_,_,xs,h,rfl,⟨k,rfl⟩,(VrddhiStem.contact_iff _ _ _).mpr rfl,b,rfl⟩
  · rintro ⟨s,p,e,z,b,xs,h,rfl,⟨k,rfl⟩,hc,hs,rfl⟩
    rw [(VrddhiStem.contact_iff _ (exponent s) _).mp hc] at hs
    exact ⟨s,h,p,k,xs,hs,rfl⟩

/-! No downstream spelling assumption. Locate the grade strictly in
the left member, prove closure of the alphabet under that edit and
show that the entire right member survives up to its last vowel. -/

private theorem voiced {q : CityTone.Input} (h : CityTone.Shape q) :
    VrddhiStem.Voiced q.left.data := by
  have pos : 0 < (q.left.data.filter B132.isVowel).length := CityTone.width_pos h
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨m,v⟩ := List.mem_filter.mp hc
  refine ⟨c,m,?_⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (show c ∈ (q.first ++ q.extra).map Integration.Strong.slp from m)
  have good (a : B163.Phone) : B132.isVowel (Integration.Strong.slp a) = true →
      Integration.Strong.slp a ∈ B175.vowels := by
    cases a with
    | listed sym => cases sym <;> decide
    | _ => decide
  exact good a v

private def Readable (cs : Text) := ∀ c ∈ cs, (Phonemes.readChar? c).isSome = true

private theorem decode {cs : Text} (h : Readable cs) : ∃ xs, Phonemes.slp xs = String.mk cs := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h c (by simp))
    obtain ⟨xs,hxs⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have eq := congrArg String.data hxs
    change xs.map Integration.Strong.slp = cs at eq
    refine ⟨a :: xs,?_⟩
    simp [Phonemes.slp,eq,(Phonemes.readChar_iff _ _).mp ha]

private theorem raised {q : CityTone.Input} {p : Focus} (h : Fits q.left.data p) :
    ∃ xs, Phonemes.slp xs = String.mk p.change := by
  have plain : Readable p.word := by
    rw [← h.1]
    intro c hc
    obtain ⟨a,_,e⟩ := List.mem_map.mp
      (show c ∈ (q.first ++ q.extra).map Integration.Strong.slp from hc)
    exact Option.isSome_iff_exists.mpr ⟨a,(Phonemes.readChar_iff _ _).mpr e⟩
  have closed : ∀ c ∈ B175.vowels, ∀ d ∈ VerbAlternation.vrddhi c,
      (Phonemes.readChar? d).isSome = true := by decide
  apply decode
  intro c hc
  simp only [Focus.change,List.mem_append] at hc
  rcases hc with (l|m)|r
  · exact plain c (List.mem_append_left _ l)
  · exact closed _ h.2.2 _ m
  · exact plain c (List.mem_append_right _ (List.mem_cons_of_mem _ r))

def tail (v : Bool) := if v then "puraka" else "pura"
def front (v : Bool) := if v then "purak" else "pur"

private def phones (v : Bool) : B163.Stem :=
  [.listed .p,.listed .u,.listed .r,.listed .a] ++
    if v then [.listed .k,.listed .a] else []

private theorem spelled (xs : B163.Stem) (v : Bool) :
    Nominal.BaseOf (spell xs ++ tail v) (spell xs ++ front v) := by
  have inventory : ∀ p ∈ Phonemes.phones, ∀ c ∈ (Integration.Nasal.iast p).data,
      c ∈ Integration.Retroflex.alphabet := by decide
  have ending : ∀ c ∈ (front v).data, c ∈ Integration.Retroflex.alphabet := by
    cases v <;> decide
  refine ⟨?_,?_,?_⟩
  · rw [String.data_append,String.data_append,List.append_assoc]
    cases v <;> rfl
  · have nonempty : (front v).data ≠ [] := by cases v <;> decide
    simp [nonempty]
  · intro c hc
    rw [String.data_append,Phonemes.spell_data] at hc
    rcases List.mem_append.mp hc with l|r
    · obtain ⟨a,_,m⟩ := List.mem_flatMap.mp l
      exact inventory a (Phonemes.inventory_exact.2.2 a) c m
    · exact ending c r

private theorem unpack {q : CityTone.Input} {v : Bool} {a : NorthPlace.Plan}
    (h : CityTone.Selected q v a) :
    ∃ s, a = plan s ∧ ['p','u','r'] ++ exponent s = (Phonemes.slp (phones v)).data := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact ⟨.vunj,rfl,rfl⟩
  · exact ⟨.anj,rfl,rfl⟩
  · exact ⟨.an,rfl,rfl⟩

def withPura (p : Focus) : Focus := {p with post := p.post ++ "pura".data}

private theorem extend {q : CityTone.Input} {p : Focus} (h : Fits q.left.data p) :
    Fits q.whole.data (withPura p) := by
  refine ⟨?_,h.2⟩
  change q.left.data ++ "pura".data = _
  rw [h.1]
  simp [Focus.word,withPura]

private theorem remove (p : Focus) (e : Text) :
    VrddhiStem.clip (withPura p).change e = p.change ++ ['p','u','r'] := by
  have eq : (withPura p).change = (p.change ++ ['p','u','r']) ++ ['a'] := by
    simp [withPura,Focus.change,List.append_assoc]
  rw [eq,eq_comm,← VrddhiStem.contact_iff]
  exact Or.inl ⟨by simp [VrddhiStem.Cut],by simp⟩

/-- The external criterion grades only the left constituent and
spells out the right part from the lexical vṛddha classification.
The executable code operates on the whole host and the winning
marked suffix. No derivative or nominal parser test occurs here. -/
def LocalStem (q : CityTone.Input) (v : Bool) (w : String) :=
  ∃ p xs, Fits q.left.data p ∧ Phonemes.slp xs = String.mk p.change ∧
    w = spell xs ++ tail v

-- connects: Panini.Whole.CityTone | Panini.Whole.VrddhiStem | transfer | The actual winner and source spell out the correctly graded left member followed by pura or puraka.
theorem transfer {q : CityTone.Input} {v : Bool} {y : CityTone.Output}
    (h : CityTone.Derives q v y) (w : String) : build y = some w ↔ LocalStem q v w := by
  have enough : ∃ w, LocalStem q v w := by
    obtain ⟨p,hp⟩ := VrddhiStem.located _ (voiced h.1)
    have f := (VrddhiStem.seek_iff _ _).mp hp
    obtain ⟨xs,e⟩ := raised (q := q) f
    exact ⟨_,p,xs,f,e,rfl⟩
  have back (z : String) (k : LocalStem q v z) : build y = some z := by
    obtain ⟨p,xs,f,g,rfl⟩ := k
    obtain ⟨shape,_,_,_,_,_,hst,hsel⟩ := h
    obtain ⟨s,ha,he⟩ := unpack hsel
    have found : seek y.2.2.1.data = some (withPura p) := by
      rw [hst,shape.1,VrddhiStem.seek_iff]
      exact extend f
    apply (build_iff ..).mpr
    refine ⟨s,withPura p,exponent s,_,_,xs ++ phones v,ha,(exposed_iff ..).mpr rfl,
      (grade_iff ..).mpr ⟨found,rfl⟩,(VrddhiStem.contact_iff _ (exponent s) _).mpr rfl,?_,?_⟩
    · rw [remove,List.append_assoc,he]
      have ge : xs.map Integration.Strong.slp = p.change := congrArg String.data g
      simp [Phonemes.slp,ge]
    · rw [Phonemes.spell_append]
      cases v <;> rfl
  refine ⟨fun b => ?_,back w⟩
  obtain ⟨z,k⟩ := enough
  exact Option.some.inj ((back z k).symm.trans b) ▸ k

structure Request where
  village : CityTone.Input
  gender : Paradigm.Gender
  cas : B063.Case
  count : Nat

abbrev Record := Bool × CityTone.Output
def nominal (q : Request) (w : String) : Nominal.Request :=
  ⟨w,q.gender,q.cas,q.count⟩

def Domain (q : Request) := 0 < q.count ∧ CityTone.Accepted q.village

def Sends (q : Request) (r : Record) (n : Nominal.Request) :=
  0 < q.count ∧ CityTone.Derives q.village r.1 r.2 ∧
    ∃ w, LocalStem q.village r.1 w ∧ n = nominal q w

def prepare (q : Request) : List (Record × Nominal.Request) :=
  if 0 < q.count then
    (CityTone.run q.village).filterMap fun r =>
      (build r.2).map fun w => (r,nominal q w)
  else []

theorem prepare_iff (q : Request) (r : Record) (n : Nominal.Request) :
    (r,n) ∈ prepare q ↔ Sends q r n := by
  by_cases k : 0 < q.count
  · rw [prepare,if_pos k,List.mem_filterMap]
    constructor
    · rintro ⟨u,h,e⟩
      obtain ⟨w,b,eq⟩ := Option.map_eq_some.mp e
      cases eq
      have d := (CityTone.run_iff q.village r.1 r.2).mp h
      exact ⟨k,d,w,(transfer d _).mp b,rfl⟩
    · rintro ⟨_,d,w,h,rfl⟩
      exact ⟨r,(CityTone.run_iff ..).mpr d,
        Option.map_eq_some.mpr ⟨w,(transfer d _).mpr h,rfl⟩⟩
  · simp [prepare,Sends,k]

theorem progress (q : Request) : Domain q ↔ ∃ r n, Sends q r n := by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨v,y,h⟩ := (CityTone.progress q.village).mp ok
    obtain ⟨p,hp⟩ := VrddhiStem.located _ (voiced h.1)
    have f := (VrddhiStem.seek_iff _ _).mp hp
    obtain ⟨xs,e⟩ := raised (q := q.village) f
    exact ⟨(v,y),_,k,h,_,⟨p,xs,f,e,rfl⟩,rfl⟩
  · rintro ⟨r,_,k,d,_⟩
    exact ⟨k,(CityTone.progress _).mpr ⟨r.1,r.2,d⟩⟩

def place : Pass Request Record Nominal.Request :=
  ⟨Domain,Sends,prepare,prepare_iff,progress⟩

-- connects: Panini.Whole.CityTone | Panini.Whole.Attachment | safe | Every licensed reading reaches the short-a parser with no extra hypothesis on the derived spelling.
theorem safe : place.Feeds (Nominal.grammar false) := by
  intro q r n h
  obtain ⟨k,_,_,⟨p,xs,_,_,rfl⟩,rfl⟩ := (show Sends q r n from h)
  exact ⟨⟨_,spelled xs r.1⟩,k⟩

abbrev History := Record × Nominal.Request × Nominal.History
def grammar : Pass Request History String := place.chain (Nominal.grammar false) safe

def Reading (q : Request) (h : History) (word : String) :=
  Sends q h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 word

-- connects: Panini.Whole.CityTone | Panini.Whole.Nominal | sound_complete | One accented source occurrence yields a new case-number history on its local derivative.
theorem sound_complete (q : Request) (h : History) (word : String) :
    (h,word) ∈ grammar.run q ↔ Reading q h word := grammar.checked _ _ _

theorem productive (q : Request) : grammar.run q ≠ [] ↔ Domain q :=
  (grammar.productive q).symm

/-- Read the word back against the complete short-a case analysis.
The observed case and number belong to the fresh stem. -/
-- connects: Panini.Whole.CityTone | Panini.Whole.Nominal | readback | Invert the word through the inflection table with the independently characterized graded village stem.
theorem readback (q : Request) (word : String) :
    word ∈ grammar.outputs q ↔ ∃ v y w n, CityTone.Derives q.village v y ∧
      LocalStem q.village v w ∧ Nominal.Numbered q.count n ∧
        (q.cas,n) ∈ Paradigm.analyze w q.gender word := by
  rw [Pass.realizes]
  change (∃ h, Reading q h word) ↔ _
  constructor
  · rintro ⟨⟨r,x,t⟩,⟨_,d,w,k,e⟩,h⟩
    change x = nominal q w at e
    subst x
    obtain ⟨n,num,ok⟩ := (Nominal.inverse (nominal q w) word).mp ⟨t,h⟩
    exact ⟨r.1,r.2,w,n,d,k,num,ok⟩
  · rintro ⟨v,y,w,n,d,k,num,ok⟩
    have pos : 0 < q.count := by cases n <;> simp only [Nominal.Numbered] at num <;> omega
    obtain ⟨t,h⟩ := (Nominal.inverse (nominal q w) word).mpr ⟨n,num,ok⟩
    exact ⟨((v,y),nominal q w,t),⟨pos,d,w,k,rfl⟩,h⟩

private theorem atMostOne (q : Request) : (prepare q).length ≤ 1 := by
  have small : (CityTone.run q.village).length ≤ 1 := by
    simpa only [Pass.outputs,CityTone.grammar,List.length_map] using CityTone.bounded q.village
  unfold prepare
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) small
  · simp

/-- A single bounded CityTone call, structural first-vowel and
transliteration traversals, and one finite nominal pass. The only
way to get two words is the alternative ablative singular pause. -/
theorem bounded (q : Request) :
    (grammar.outputs q).length ≤ 2 ∧ (grammar.outputs q).Nodup ∧
    ((grammar.outputs q).length = 2 ↔ Domain q ∧ q.cas = .abl ∧ q.count = 1) := by
  have small := atMostOne q
  have ready : Domain q ↔ prepare q ≠ [] := place.productive q
  rw [grammar,Pass.outputs_chain]
  change ((prepare q).map Prod.snd |>.flatMap (Nominal.grammar false).outputs).length ≤ 2 ∧
    ((prepare q).map Prod.snd |>.flatMap (Nominal.grammar false).outputs).Nodup ∧
    (((prepare q).map Prod.snd |>.flatMap (Nominal.grammar false).outputs).length = 2 ↔ _)
  rw [ready]
  cases t : prepare q with
  | nil => simp
  | cons a rest =>
    cases rest with
    | cons b bs => simp [t] at small
    | nil =>
      obtain ⟨r,x⟩ := a
      have ok := (prepare_iff q r x).mp (by simp [t])
      obtain ⟨pos,_,w,⟨p,xs,_,_,e⟩,eq⟩ := ok
      subst x w
      let m := nominal q (spell xs ++ tail r.1)
      obtain ⟨_,_,⟨_,n,_,num,_,_⟩⟩ :=
        (Nominal.attachment.progress m).mp ⟨⟨_,spelled xs _⟩,pos⟩
      have length := Nominal.multiplicity false m _ n (spelled xs _) num
      have one : n = .sg ↔ q.count = 1 := by
        change Nominal.Numbered q.count n at num
        cases n <;> simp [Nominal.Numbered] at num ⊢ <;> omega
      have size : ((Nominal.grammar false).outputs m).length =
          if q.cas = .abl ∧ q.count = 1 then 2 else 1 := by
        rw [Pass.outputs,List.length_map,length]
        simp only [m,nominal,one]
      simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
      refine ⟨?_,Nominal.distinct false m,?_⟩
      · rw [size]
        split <;> decide
      · rw [size]
        by_cases h : q.cas = .abl ∧ q.count = 1 <;> simp [h]

/-! The controls compare entire result lists. In particular the
source can be singular even when its derivative denotes many. -/

private def sample (first : String) (extra : String := "") : Request :=
  ⟨{ first := (Phonemes.readSLP? first).getD []
     extra := (Phonemes.readSLP? extra).getD []
     area := .north
     frame := ⟨⟨1,first ++ extra ++ "pura",.sup 18⟩,2,[1,2],[(1,2)]⟩ },
   .neuter,.nom,1⟩

theorem witnesses :
    grammar.outputs (sample "Siva") = ["śaivapuram"] ∧
    grammar.outputs {sample "nAndI" with gender := .masc} = ["nāndīpurakaḥ"] ∧
    grammar.outputs {sample "kAntI" with gender := .masc} = ["kāntīpurakaḥ"] ∧
    grammar.outputs {sample "Siva" with cas := .instr} = ["śaivapureṇa"] ∧
    grammar.outputs {sample "nAndI" with cas := .instr} = ["nāndīpurakeṇa"] ∧
    grammar.outputs {sample "Siva" with cas := .abl} = ["śaivapurāt","śaivapurād"] ∧
    grammar.outputs {sample "Siva" with count := 5} = ["śaivapurāṇi"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def report (q : Request) :=
  (grammar.run q).map fun (h,w) => (h.1.2.1,h.1.2.2.2.2,h.2.2.1,w)

/-- A supplied two-part versus simple first member, with identical
source spelling and geography. The two pitches change the history,
while erasure of the distinct markers merges the inflected forms. -/
theorem pitch_pair :
    report (sample "arizwa" "Srita") =
      [([.low,.low,.low,.low,.udatta,.low,.low],.plain "aṇ",0,"āriṣṭaśritapuram")] ∧
    report (sample "arizwaSrita") =
      [([.low,.low,.low,.low,.low,.low,.udatta],.plain "añ",0,"āriṣṭaśritapuram")] := by
  exact ⟨rfl,rfl⟩

theorem reject :
    let q := sample "Siva"
    grammar.outputs {q with count := 0} = [] ∧
    grammar.outputs {q with village.frame.source.ending := .sup 0} = [] ∧
    grammar.outputs {q with village.frame.dependencies := []} = [] ∧
    grammar.outputs {q with village.frame.source.stem := "nAndIpura"} = [] ∧
    grammar.outputs {q with village.numbers := [.plural], count := 5} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.PlaceRead
