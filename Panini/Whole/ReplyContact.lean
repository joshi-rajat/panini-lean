import Panini.Certified.ConsonantChoice
import Panini.Certified.Opening
import Panini.Certified.Hiatus
import Panini.Whole.Unknown

/-!
# Two ways to require hiatus at the next vowel

The input to external contact consists of separately analysed words.
The preceding word has either undergone the adas change or received the
sentence-final pitch of a return blessing. We ask whether 6.1.125 requires
unshortened hiatus at this very boundary. A negative answer leaves the
boundary for other rules. No quotation, additional designations, Vedic
alternatives or general computation of asiddha is included.

For adas use the specific visibility reading of the Nyāsa at 1.1.12
as in Derivation.ProtectedForms. Start with the actual d and adjacent
ordinary vowel, already fused where applicable. Include a possible coda.
The analysis supplies the history of tyadādi substitution and a list of
mentions. Equal identifiers refer to the same individual. The list covers
the denotation even where an overt ending has disappeared. This is a
test of local replacements, leaving the preceding inflection out of scope.
For example the fused nominatives there give adau and ade. The tests
vary analysis fields independently, including unattested combinations.

The second analysis takes the historical formula in the Kāśikā at 8.2.83.
The speech roles in an identified preceding greeting and the response
must be reversed. Names and gotras are given as identities independent
of case forms. We apply the local options of 83 before the separate
discussion at 86. A final consonant does not stop the change to the last
nucleus but prevents immediate vowel contact. The contact test assumes
that any pluta assigned is audible. We do not realize diphthongs or infer
the analysis of a blessing from words alone.

* [Kāśikā at 8.2.80–83](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/)
* [Nyāsa at 1.1.12](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.12.htm)
* [Kāśikā at 6.1.125](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm)
-/

namespace Panini.Whole.ReplyContact

open Batch Certified ConsonantChoice
open WordEndings (Vocalic Tone Nucleus Line)

structure Boundary where
  next : Hiatus.Letter
  connected : Bool := true

def toPhone : Vocalic → B126.Phone
  | .a => .p .a | .aa => .aa | .i => .p .i | .ii => .ii
  | .u => .p .u | .uu => .uu | .r => .p .«ṛ» | .rr => .rr
  | .l => .p .«ḷ» | .e => .p .e | .o => .p .o | .ai => .p .ai | .au => .p .au

def letter (x : Nucleus) : Hiatus.Letter :=
  {value := some (toPhone x.vowel), pluta := x.pluta, tone := match x.tone with
    | .high => .high | .low => .low | .svarita => .svarita}

def block (b : Boundary) (x : Nucleus) (closed marked : Bool) :=
  let c := Hiatus.hold (letter x) b.next
  Hiatus.protection {c := {c with connected := b.connected && !closed}, pragrhya := marked}

def Adjacent (b : Boundary) := b.connected = true ∧ Hiatus.Vowel b.next

theorem block_iff (b : Boundary) (x : Nucleus) (closed marked : Bool) :
    block b x closed marked = true ↔
      Adjacent b ∧ closed = false ∧ (marked = true ∨ x.pluta = true) := by
  have voc : Hiatus.Vowel (letter x) := by
    refine ⟨toPhone x.vowel,rfl,?_⟩
    cases x.vowel <;> decide
  simp only [block,Hiatus.exactProtection.iff_spec,Hiatus.ProtectionSpec,
    Hiatus.AtTrigger,Hiatus.hold,Hiatus.preserve,voc,Adjacent]
  simp [letter,and_assoc,and_left_comm,and_comm]

/-! ## From distinct denotata to the replacement before the boundary -/

def Three (l : List Nat) : Prop :=
  ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem three_distinct (l : List Nat) (h : l.Nodup) :
    2 < l.length ↔ Three l := by
  match l with
  | [] | [_] => simp [Three]
  | [a,b] =>
    simp only [Three,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · simp
    · rintro ⟨x,y,z,hx,hy,hz,d,e,f⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        rcases hz with rfl | rfl <;> contradiction
  | a :: b :: c :: rest =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at h
    exact iff_of_true (by simp) ⟨a,b,c,by simp,by simp,by simp,h.1.1,h.1.2.1,h.2.1.1⟩

theorem count_iff (l : List Nat) : 2 < (Unknown.unique l).length ↔ Three l := by
  rw [three_distinct _ (Unknown.nodup _)]
  simp [Three]

structure Deictic where
  mentions : List Nat
  adjacent : Vocalic
  afterTyad : Bool := true
  coda : List Sound := []

abbrev Pair := Sound × Vocalic

def probe (d : Deictic) (p : Pair) : Demonstrative :=
  {following := d.adjacent, fromTyad := d.afterTyad, denoted := (Unknown.unique d.mentions).length,
    out := p}

def replacements (d : Deictic) : List Pair :=
  if pluralMi (probe d (.m,.ii)) then [(.m,.ii)]
  else [(.m,uGrade d.adjacent)].filter (fun p => generalMu (probe d p))

def Special (d : Deictic) := d.adjacent = .e ∧ Three d.mentions

def Replaced (d : Deictic) (p : Pair) :=
  p.1 = .m ∧ ((Special d ∧ p.2 = .ii) ∨
    (¬Special d ∧ d.afterTyad = true ∧ SameTimeU d.adjacent p.2))

theorem replacements_iff (d : Deictic) (p : Pair) :
    p ∈ replacements d ↔ Replaced d p := by
  obtain ⟨consonant,v⟩ := p
  have key : pluralMi (probe d (.m,.ii)) = true ↔ Special d := by
    rw [exactPluralMi.iff_spec]
    simp [PluralMiSpec,probe,count_iff,Special]
  by_cases h : Special d
  · simp [replacements,(key.mpr h),Replaced,h]
  · rw [replacements,if_neg (mt key.mp h)]
    simp [exactGeneralMu.iff_spec,GeneralMuSpec,
      probe,Replaced,h,← uGrade_iff,and_assoc,and_left_comm,and_comm]

def openingPhone (v : Vocalic) : Pragrhya.Phone :=
  match toPhone v with
  | .p sound => .listed sound
  | .aa => .longA | .ii => .longI | .uu => .longU | .rr => .longR

def designation (p : Pair) :=
  Opening.licensed .adas
    ⟨.word [.listed .a,.listed p.1] (openingPhone p.2) {adas := true},.other,.marked⟩

theorem designation_iff (v : Vocalic) :
    designation (.m,v) = true ↔ v = .ii ∨ v = .uu ∨ v = .e := by
  have pre : ∃ xs : List Pragrhya.Phone, [.listed .a,.listed .m] = xs ++ [.listed .m] :=
    ⟨[.listed .a],rfl⟩
  rw [designation,Opening.exactAdas.iff_spec]
  cases v <;> simp [Opening.meaning,Pragrhya.Ground,Pragrhya.Form.analysis,
    Pragrhya.Form.initial,Pragrhya.Form.last,pre,openingPhone,toPhone]

def adas (d : Deictic) (b : Boundary) :=
  (replacements d).map fun p =>
    (p,block b ⟨p.2,.low,false⟩ (!d.coda.isEmpty) (designation p))

def AdasContact (d : Deictic) (b : Boundary) (p : Pair) (protectedEdge : Bool) :=
  Replaced d p ∧ (protectedEdge = true ↔
    Adjacent b ∧ d.coda = [] ∧ (p.2 = .ii ∨ p.2 = .uu))

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Opening | adas_contact_iff | Count distinct referents to decide the competing changes and test the resulting m and vowel for designation.
-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | adas_contact_iff | Require hiatus precisely when the newly designated vowel reaches the next vowel.
theorem adas_contact_iff (d : Deictic) (b : Boundary) (p : Pair) (keep : Bool) :
    (p,keep) ∈ adas d b ↔ AdasContact d b p keep := by
  simp only [adas,List.mem_map,replacements_iff,Prod.mk.injEq,
    AdasContact]
  conv => lhs; arg 1; ext; rw [and_left_comm]
  rw [exists_eq_left]
  refine and_congr_right fun h => ?_
  have ne : p.2 ≠ .e := by
    rcases h.2 with ⟨_,k⟩ | ⟨_,_,⟨_,k⟩|⟨_,k⟩⟩ <;> simp [k]
  obtain ⟨consonant,v⟩ := p
  have m : consonant = .m := h.1
  subst consonant
  rw [Bool.eq_iff_iff,block_iff,designation_iff]
  simp [ne,iff_comm]

/-! ## Checking the antecedent of a blessing and realizing its pitch -/

structure Salutation where
  greeter : Nat
  recipient : Nat
  cited : List Address

structure Response where
  antecedent : Option Salutation
  speaker : Nat
  addressee : Nat
  blessing : Bool := true
  female : Bool := false
  category : Social := .other
  terminal : Address
  earlier : Line := []
  vowel : Vocalic
  pitch : Tone := .low
  coda : List Sound := []

def greeting (r : Response) : Greeting :=
  {cited := (r.antecedent.map Salutation.cited).getD [], terminal := r.terminal,
   blessing := r.blessing, female := r.female, category := r.category,
   responseToGreeting := r.antecedent.any fun g =>
     g.greeter == r.addressee && g.recipient == r.speaker}

def plain (r : Response) : Nucleus := ⟨r.vowel,r.pitch,false⟩
def high (r : Response) : Nucleus := ⟨r.vowel,.high,true⟩

def proposal (r : Response) (v : Nucleus) : Reply :=
  ⟨greeting r,⟨r.earlier ++ [plain r],r.earlier ++ [v]⟩⟩

def answers (r : Response) :=
  [high r,plain r].filter fun v => returnPitch (proposal r v)

/-- A particle may stand alone. An identity must be repeated from
the very greeting whose participants now exchange roles. -/
def Echo (r : Response) :=
  ∃ g, r.antecedent = some g ∧ g.greeter = r.addressee ∧ g.recipient = r.speaker ∧
    ((r.terminal ∈ g.cited ∧ ((∃ id, r.terminal = .name id) ∨
      (∃ id, r.terminal = .lineage id))) ∨ r.terminal = .bhos)

def Blessing (r : Response) :=
  r.blessing = true ∧ r.female = false ∧ r.category ≠ .sudra ∧ Echo r

def Inflection (r : Response) (v : Nucleus) :=
  v = ⟨r.vowel,.high,true⟩ ∨
   ((r.terminal = .bhos ∨ r.category = .rajanya ∨ r.category = .vis) ∧
    v = ⟨r.vowel,r.pitch,false⟩)

private theorem exchange_echo (r : Response) :
    Exchange (greeting r) ∧
      (IdentityTerm (greeting r) ∨ (greeting r).terminal = .bhos) ↔ Blessing r := by
  cases h : r.antecedent <;>
    simp [Exchange,IdentityTerm,greeting,h,Blessing,Echo]
  simp [and_assoc,and_left_comm,and_comm]

theorem pitch_iff (r : Response) (v : Nucleus) :
    returnPitch (proposal r v) = true ↔ Blessing r ∧ Inflection r v := by
  rw [exactReturnPitch.iff_spec,ReturnSpec,← and_assoc]
  simp only [proposal,← WordEndings.changeLast_iff]
  rw [exchange_echo]
  simp [WordEndings.changeLast,WordEndings.changeFirst,WordEndings.prolong,
    plain,Inflection,Flexible,greeting]
  exact fun _ => or_congr eq_comm Iff.rfl

theorem answers_iff (r : Response) (v : Nucleus) :
    v ∈ answers r ↔ Blessing r ∧ Inflection r v := by
  rw [answers,List.mem_filter,pitch_iff]
  refine and_iff_right_of_imp fun h => ?_
  rcases h.2 with e | ⟨_,e⟩ <;> simp [e,high,plain]

/-- The particle carries a coda even if no further consonant was supplied. -/
def reply (r : Response) (b : Boundary) :=
  (answers r).map fun v =>
    (v,block b v (r.terminal == .bhos || !r.coda.isEmpty) false)

def ReplyContact (r : Response) (b : Boundary) (v : Nucleus) (keep : Bool) :=
  Blessing r ∧ Inflection r v ∧
  (keep = true ↔ Adjacent b ∧ r.terminal ≠ .bhos ∧ r.coda = [] ∧ v.pluta = true)

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Hiatus | reply_contact_iff | Only an exposed prolonged final nucleus of the licensed blessing forces hiatus before the next vowel.
theorem reply_contact_iff (r : Response) (b : Boundary) (v : Nucleus) (keep : Bool) :
    (v,keep) ∈ reply r b ↔ ReplyContact r b v keep := by
  simp only [reply,List.mem_map,answers_iff,Prod.mk.injEq,ReplyContact]
  conv => lhs; arg 1; ext; rw [and_left_comm]
  rw [exists_eq_left,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Bool.eq_iff_iff,block_iff]
  simp [and_assoc,iff_comm]

/-- Recover the source of a contrast in hiatus across the two readings.
The option of retaining bhos unchanged can never produce this contrast. -/
theorem contrast_iff (r : Response) (b : Boundary) :
    ((high r,true) ∈ reply r b ∧ (plain r,false) ∈ reply r b) ↔
    Blessing r ∧ Adjacent b ∧ r.terminal ≠ .bhos ∧ r.coda = [] ∧
      (r.category = .rajanya ∨ r.category = .vis) := by
  rw [reply_contact_iff,reply_contact_iff]
  simp only [ReplyContact,Inflection,high,plain]
  by_cases h : r.terminal = .bhos <;>
    simp [h,and_assoc,and_left_comm,and_comm]

private def atra : Boundary := ⟨Hiatus.lit .a,true⟩

private def many : Deictic := {mentions := [1,2,1,3],adjacent := .e}

/-- The general grant for ade loses to the plural one even when both
are available. Duplicated mentions cannot supply a third individual. -/
example :
    generalMu (probe many (.m,.uu)) = true ∧
    adas many atra = [((.m,.ii),true)] ∧
    adas {many with afterTyad := false} atra = [((.m,.ii),true)] ∧
    adas {many with mentions := [1,2,1],afterTyad := false} atra = [] ∧
    adas {many with mentions := [1,2],adjacent := .au} atra = [((.m,.uu),true)] := by
  decide

example :
    adas {many with coda := [.s]} atra = [((.m,.ii),false)] ∧
    adas many ⟨Hiatus.lit .k,true⟩ = [((.m,.ii),false)] ∧
    adas {many with adjacent := .a} atra = [((.m,.u),false)] := by
  decide

private def blessing : Response :=
  {antecedent := some ⟨11,23,[.name "devadatta"]⟩,speaker := 23,addressee := 11,
    terminal := .name "devadatta",earlier := [⟨.e,.low,false⟩],vowel := .a}

example :
    reply blessing atra = [(⟨.a,.high,true⟩,true)] ∧
    reply {blessing with category := .vis} atra =
      [(⟨.a,.high,true⟩,true),(⟨.a,.low,false⟩,false)] ∧
    reply {blessing with terminal := .bhos,vowel := .o} atra =
      [(⟨.o,.high,true⟩,false),(⟨.o,.low,false⟩,false)] := by
  decide

example :
    reply {blessing with terminal := .lineage "gārgya"} atra = [] ∧
    reply {blessing with addressee := 12} atra = [] ∧
    reply {blessing with blessing := false} atra = [] ∧
    reply {blessing with female := true} atra = [] ∧
    reply {blessing with category := .sudra} atra = [] ∧
    reply {blessing with antecedent := none,terminal := .bhos} atra = [] := by
  decide

end Panini.Whole.ReplyContact
