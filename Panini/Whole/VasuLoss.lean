import Panini.Whole.FinalLoss
import Panini.Whole.Attachment
import Panini.Certified.CompoundTails
import Panini.Certified.PronounScope
import Panini.Certified.StemEndings
import Panini.Certified.StemElisions

/-!
# When the two audible plural endings in -as require different vowels

This is the pād branch of the bha heading. We start with an analyzed
masculine compound in pāda, its assigned case and a count of referents.
The left member is su in praise or a comparison with a tiger or elephant.
Only the bahuvrīhi with samāsānta loss enters this pass. Hasti-pāda is
excluded from *this* path and can have its own short-a declension.
No initial numeral, feminine, address, accent or external sandhi.

VanStem and FeminineChoice study feminine alternatives including numeral
compounds. WeakStem treats final an. Here the actual compound operation
supplies the otherwise assumed historical identity of pād to 6.4.130.
We keep the indexed suP and its audible residue separate through 1.4.18.
Five cells suffice to distinguish a strong vowel, a weak vowel and a
consonant. Only the entire inflected word goes to the pause operation.

* Kāśikā gives vyāghra and the hastyādi exception, and separately the
  praise reading of su. Nyāsa locates the deletion at the end of pāda.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.138.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.140.htm
* Kāśikā on the first five endings and the exception to pada.
  Tattvabodhinī at 1.4.18 explicitly guards supādau and supādaḥ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* Kāśikā on transmitted scope, the reduced component and the strong
  counterexamples. Laghu at 130 gives supadaḥ, supadā and supādbhyām.
  The tiger comparison's obliques below are predictions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.129.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.130.htm
-/

namespace Panini.Whole.VasuLoss
open Batch Certified Derivation Integration
open B063 (Case Count)
open Grammar

inductive First where
  | praise | tiger | elephant
  deriving DecidableEq, Repr

def First.key : First → String
  | .praise => "su" | .tiger => "vyAGra" | .elephant => "hastin"

def First.iast : First → String
  | .praise => "su" | .tiger => "vyāghra" | .elephant => "hastin"

structure Input where
  first : First
  row : Case
  count : Nat
  kind : CompoundsFinal.Kind := .bahu

def frame (x : Input) : CompoundsFinal.Frame :=
  {kind := x.kind, left := x.first.key, right := "pAda",
   comparison := if x.first == .praise then .none else .leftStandard}

def offer (x : Input) : CompoundTails.Query :=
  {f := frame x, out := CompoundTails.applyStep (frame x) (.change .lopa)}

open CompoundTails in
def grant (x : Input) :=
  run .bahu (.change .lopa) false (ending "pAda" footSimile) (offer x) ||
  run .bahu (.change .lopa) false (ending "pAda" (fun f _ => countOrSu f)) (offer x)

def Eligible (x : Input) := x.kind = .bahu ∧ x.first ≠ .elephant

theorem grant_iff (x : Input) : grant x = true ↔ Eligible x := by
  rw [grant,Bool.or_eq_true,CompoundTails.exactFootSimile.iff_spec,
    CompoundTails.exactCountFeet.iff_spec]
  have done : CompoundTails.Replaced (offer x) "pAd" .lopa := ⟨rfl,rfl,rfl⟩
  simp only [CompoundTails.footSimileSpec,CompoundTails.countFeetSpec,
    CompoundTails.Initial,done]
  cases h : x.first <;> simp [Eligible,offer,frame,h,First.key]

/-- Consume the very two pieces and lopa tag of the tested proposal. -/
def pieces (x : Input) : String × String :=
  match (offer x).out with
  | (⟨_,[.member l,.member r]⟩,some .lopa) => (l,r)
  | _ => ("","")

theorem handed (x : Input) : pieces x = (x.first.key,"pAd") := rfl

inductive Ending where
  | au | jas | sas | ta | bhyam
  deriving DecidableEq, Repr

def Ending.slot : Ending → Case × Count
  | .au => (.nom,.du) | .jas => (.nom,.pl) | .sas => (.acc,.pl)
  | .ta => (.instr,.sg) | .bhyam => (.instr,.du)

def Ending.taught : Ending → List B008.Phone
  | .au => FinalLoss.teaching .du
  | .jas => FinalLoss.teaching .pl
  | .sas => [.c .sh,B008.oral .a,.c .s]
  | .ta => [.c (.stop .retroflex .voiceless),B008.oral .aa]
  | .bhyam => [.c (.stop .labial .voicedAsp),.c .y,B008.oral .aa,.c (.stop .labial .nasal)]

def Ending.log (e : Ending) := Markers.parse Address.domain e.taught
def audible (e : Ending) := Markers.spell (Markers.audible e.log)

def endingText : Ending → String
  | .au => "au" | .jas | .sas => "as" | .ta => "ā" | .bhyam => "bhyām"

theorem recitation (e : Ending) :
    Markers.spell e.taught = Nominal.recorded e.slot.1 e.slot.2 ∧
    audible e = endingText e := by
  cases e with
  | au => exact ⟨(FinalLoss.alignment .du).2.2.2.2.2.1,rfl⟩
  | jas => exact ⟨(FinalLoss.alignment .pl).2.2.2.2.2.1,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

/-- The same bhyām would be available in two more rows. Keep its index. -/
def parse (c : Case) : String → Option Ending
  | "au" => some .au
  | "jas" => some .jas
  | "śas" => some .sas
  | "ṭā" => some .ta
  | "bhyām" => if c == .instr then some .bhyam else none
  | _ => none

theorem parse_iff (c : Case) (n : Count) (e : Ending) :
    parse c (B063.sup c n) = some e ↔ c = e.slot.1 ∧ n = e.slot.2 := by
  cases c <;> cases n <;> cases e <;> decide

def attach (x : Input) (n : Count) :=
  let u := (pieces x).1 ++ (pieces x).2
  let s := Nominal.notationOf (Nominal.recorded x.row n)
  if Nominal.acceptsNumber x.row x.count n &&
      Feminines.inflect ⟨.stem,u,x.row,n,u,s⟩ then parse x.row s else none

def select (x : Input) :=
  if grant x then (NumberCase.number? x.count).bind (attach x) else none

def Licensed (x : Input) (e : Ending) :=
  Eligible x ∧ x.row = e.slot.1 ∧ Nominal.Numbered x.count e.slot.2

-- connects: Panini.Certified.CompoundTails | Panini.Whole.Attachment | selected | Locate the counted suP on the compound that actually lost its final a, excluding the elephant comparison and two other bhyām slots.
theorem selected (x : Input) (e : Ending) : select x = some e ↔ Licensed x e := by
  have atColumn (n : Count) : attach x n = some e ↔
      Nominal.Numbered x.count n ∧ x.row = e.slot.1 ∧ n = e.slot.2 := by
    simp [attach,Nominal.number_iff,(Nominal.recitations x.row n).2.1,
      Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal,parse_iff]
  by_cases h : Eligible x
  · simp only [select,grant_iff,h,if_true,Option.bind_eq_some,Nominal.column,atColumn,
      Licensed,true_and]
    constructor
    · rintro ⟨_,hc,_,r,rfl⟩
      exact ⟨r,hc⟩
    · rintro ⟨r,n⟩
      exact ⟨_,n,n,r,rfl⟩
  · simp [select,grant_iff,h,Licensed]

/- The extension of FinalLoss.project covers the instrumental endings
and the three removed consonants. The actual first *surviving* phone
is used for the y/ac test. -/
def phone : B008.Phone → Option B163.Phone
  | .v .aa _ false => some .aa
  | .c (.stop .labial .voicedAsp) => some (.listed .bh)
  | .c (.stop .labial .nasal) => some (.listed .m)
  | .c .y => some (.listed .y)
  | .c (.stop .palatal .voiced) => some (.listed .j)
  | .c (.stop .retroflex .voiceless) => some (.listed .«ṭ»)
  | .c .sh => some (.listed .«ś»)
  | p => (FinalLoss.project p).map Phonemes.from126

def kept (e : Ending) := (Markers.audible e.log).filterMap phone
def lost (e : Ending) := (Markers.deleted e.log).filterMap phone

theorem faithful (e : Ending) :
    Nasal.spell (kept e) = audible e ∧
    Nasal.spell (lost e) = Markers.spell (Markers.deleted e.log) ∧
    kept e ≠ [] := by cases e <;> decide

def strong (e : Ending) :=
  PronounScope.endingRule .ordinary
    ⟨.masculine,.sup ⟨match e.slot.1 with
      | .nom => .nominative | .acc => .accusative | _ => .instrumental,
      match e.slot.2 with | .sg => .singular | .du => .dual | .pl => .plural⟩⟩

theorem strong_iff (e : Ending) : strong e = true ↔ e = .au ∨ e = .jas := by
  rw [strong,PronounScope.exactSut.iff_spec]
  cases e <;> simp [Ending.slot,PronounScope.sutSpec]

def suffix (e : Ending) : Bases.Suffix :=
  {family := .sup (Nominal.cellIndex e.slot.1 e.slot.2),
   onset := ((kept e).headD .aa).base, markers := (lost e).map B163.Phone.base,
   sarvanamasthana := strong e}

def edge (e : Ending) (t : Bases.Title) : Bases.Edge :=
  ⟨[.p,.a,.d],some (suffix e),t⟩

inductive Status where
  | strong | pada | bha
  deriving DecidableEq, Repr

def status (e : Ending) : Status :=
  if Bases.classify Bases.bha (edge e .bha) then .bha
  else if Bases.classify Bases.svadi (edge e .pada) then .pada
  else .strong

def expected : Ending → Status
  | .au | .jas => .strong | .bhyam => .pada | .ta | .sas => .bha

-- connects: Panini.Certified.PronounScope | Panini.Certified.Bases | designation | At identical plural residues, the suṬ exclusion is sensitive to the original slot. The instrumental dual preserves the ordinary consonant boundary.
theorem designation (e : Ending) : status e = expected e := by
  have ordinary : Bases.normal (suffix e) ↔ ¬(e = .au ∨ e = .jas) := by
    simp [Bases.normal,suffix,← Bool.not_eq_true,strong_iff]
  have sv : Bases.classify Bases.svadi (edge e .pada) ↔ ¬(e = .au ∨ e = .jas) := by
    simp [Bases.exactSvadi.iff_spec,Bases.svadiSpec,edge,ordinary]
  have bh : Bases.classify Bases.bha (edge e .bha) ↔ e = .sas ∨ e = .ta := by
    simp [Bases.exactBha.iff_spec,Bases.bhaSpec,edge,ordinary]
    cases e <;> decide
  simp only [status,bh,sv]
  cases e <;> simp [expected]

def inherits (n : Nat) :=
  StemEndings.inheritBha ⟨6,4,n,[.anga],[.bha,.anga]⟩

theorem governed (n : Nat) : inherits n = true ↔ 129 < n ∧ n ≤ 175 := by
  simp [inherits,StemEndings.exactScope.iff_spec]

def following (e : Ending) : StemElisions.Affix :=
  {tag := if e == .ta then .inst else .other, series := .nominal,
   sounds := (kept e).map Strong.slp, marks := (lost e).map Strong.slp}

def proposal (x : Input) (e : Ending) : StemElisions.Bha :=
  {prior := (pieces x).1.toList,
   part := if (offer x).out.2 == some .lopa then .padFromPada else .other,
   body := (pieces x).2.toList, following := following e,
   bha := inherits 130 && status e == .bha, out := (pieces x).1.toList ++ ['p','a','d']}

def edited (x : Input) (e : Ending) :=
  let q := proposal x e
  if StemElisions.foot q then q.out else q.prior ++ q.body

-- connects: Panini.Certified.StemEndings | Panini.Certified.StemElisions | short_iff | Transmit bha to the component replacement and distinguish exactly the two shortening slots from the remaining three.
theorem short_iff (x : Input) (e : Ending) :
    StemElisions.foot (proposal x e) ↔ e = .sas ∨ e = .ta := by
  have op : (offer x).out.2 = some CompoundTails.Substitute.lopa := rfl
  have r : inherits 130 = true := (governed _).mpr (by decide)
  rw [StemElisions.exactFoot.iff_spec]
  simp only [StemElisions.Foot,StemElisions.LocalEdit,proposal,op,handed,r,designation]
  cases e <;> simp [expected]

def beforePause (x : Input) (e : Ending) :=
  (Phonemes.slpToIAST? (String.mk (edited x e))).map fun u => u ++ audible e

def reading (x : Input) (e : Ending) :=
  x.first.iast ++ (if e = .sas ∨ e = .ta then "pad" else "pād") ++ endingText e

theorem spelling (x : Input) (e : Ending) :
    beforePause x e = some (reading x e) := by
  have short (p : First) : Phonemes.slpToIAST? (String.mk (p.key.toList ++ ['p','a','d'])) =
      some (p.iast ++ "pad") := by cases p <;> decide
  have long (p : First) : Phonemes.slpToIAST? (String.mk (p.key.toList ++ "pAd".toList)) =
      some (p.iast ++ "pād") := by cases p <;> decide
  simp only [beforePause,edited,short_iff,reading,(recitation e).2]
  split <;> simp only [proposal,handed,short,long] <;> rfl

abbrev Trace := Ending × Status

def run (x : Input) : List (Trace × String) :=
  ((select x).bind fun e =>
    (beforePause x e).map fun u => ((e,status e),FinalLoss.pause u)).toList

def Evidence (x : Input) (t : Trace) (w : String) :=
  Licensed x t.1 ∧ t.2 = expected t.1 ∧ FinalLoss.Paused (reading x t.1) w

-- connects: Panini.Certified.CompoundTails | Panini.Certified.StemElisions | complete | A counted compound reaches the short member at exactly the licensed bha contacts and retains its long vowel at both other boundaries.
-- connects: Panini.Whole.Attachment | Panini.Whole.FinalLoss | complete | Recover the actual inflectional identity and base designation from a recorded path through the final pause.
theorem complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  obtain ⟨e,b⟩ := t
  simp only [run,Option.mem_toList,Option.mem_def,Option.bind_eq_some,selected,
    spelling,Option.map,Option.some.injEq,Prod.mk.injEq,designation,
    Evidence,FinalLoss.pause_iff]
  constructor
  · rintro ⟨_,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,h,⟨rfl,rfl⟩,rfl⟩

def Domain (x : Input) :=
  Eligible x ∧ ((x.row = .nom ∧ (x.count = 2 ∨ 3 ≤ x.count)) ∨
    (x.row = .acc ∧ 3 ≤ x.count) ∨ (x.row = .instr ∧ (x.count = 1 ∨ x.count = 2)))

theorem available (x : Input) : Domain x ↔ ∃ e, Licensed x e := by
  constructor
  · rintro ⟨g,⟨r,n|n⟩ | ⟨r,n⟩ | ⟨r,n|n⟩⟩
    · exact ⟨.au,g,r,n⟩
    · exact ⟨.jas,g,r,n⟩
    · exact ⟨.sas,g,r,n⟩
    · exact ⟨.ta,g,r,n⟩
    · exact ⟨.bhyam,g,r,n⟩
  · rintro ⟨e,g,r,n⟩
    refine ⟨g,?_⟩
    cases e
    · exact .inl ⟨r,.inl n⟩
    · exact .inl ⟨r,.inr n⟩
    · exact .inr (.inl ⟨r,n⟩)
    · exact .inr (.inr ⟨r,.inl n⟩)
    · exact .inr (.inr ⟨r,.inr n⟩)

theorem progress (x : Input) : Domain x ↔ ∃ t w, Evidence x t w := by
  rw [available]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨(e,expected e),FinalLoss.pause (reading x e),h,rfl,
      (FinalLoss.pause_iff _ _).mpr rfl⟩
  · rintro ⟨⟨e,_⟩,_,h,_⟩
    exact ⟨e,h⟩

def grammar : Pass Input Trace String :=
  ⟨Domain,Evidence,run,complete,progress⟩

theorem outputs (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ e, Licensed x e ∧ FinalLoss.Paused (reading x e) w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨e,_⟩,l,_,p⟩
    exact ⟨e,l,p⟩
  · rintro ⟨e,l,p⟩
    exact ⟨(e,expected e),l,rfl,p⟩

/-- Invert a live bha path all the way to the case, cardinal and first
member. An isolated proposal on an unlicensed compound is insufficient. -/
theorem effective (x : Input) :
    (∃ e w, ((e,Status.bha),w) ∈ run x) ↔
    Eligible x ∧ ((x.row = .acc ∧ 3 ≤ x.count) ∨ (x.row = .instr ∧ x.count = 1)) := by
  simp only [complete,Evidence,FinalLoss.pause_iff]
  constructor
  · rintro ⟨e,_,⟨g,r,n⟩,b,_⟩
    refine ⟨g,?_⟩
    cases e <;> simp only [expected] at b <;> try contradiction
    · exact .inl ⟨r,n⟩
    · exact .inr ⟨r,n⟩
  · rintro ⟨g,⟨r,n⟩ | ⟨r,n⟩⟩
    · exact ⟨.sas,_,⟨g,r,n⟩,rfl,rfl⟩
    · exact ⟨.ta,_,⟨g,r,n⟩,rfl,rfl⟩

/-- All scans are finite. Count selection, the indexed parse and
transliteration are each single-valued. There is no retry or fuel. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  cases select x with
  | none => simp
  | some e => simp [spelling]

theorem plural_contrast (p : First) (k : Nat) (hk : 3 ≤ k) (hp : p ≠ .elephant) :
    audible .jas = audible .sas ∧
    grammar.outputs {first := p,row := .nom,count := k} = [p.iast ++ "pādaḥ"] ∧
    grammar.outputs {first := p,row := .acc,count := k} = [p.iast ++ "padaḥ"] := by
  have nj : select {first := p,row := .nom,count := k} = some .jas :=
    (selected _ _).mpr ⟨⟨rfl,hp⟩,rfl,hk⟩
  have na : select {first := p,row := .acc,count := k} = some .sas :=
    (selected _ _).mpr ⟨⟨rfl,hp⟩,rfl,hk⟩
  simp only [Pass.outputs,grammar,run,nj,na,Option.bind_some,spelling]
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem witnesses :
    grammar.outputs {first := .praise,row := .instr,count := 1} = ["supadā"] ∧
    grammar.outputs {first := .praise,row := .instr,count := 2} = ["supādbhyām"] ∧
    grammar.outputs {first := .praise,row := .nom,count := 2} = ["supādau"] ∧
    grammar.outputs {first := .tiger,row := .instr,count := 1} = ["vyāghrapadā"] ∧
    grammar.outputs {first := .tiger,row := .instr,count := 2} = ["vyāghrapādbhyām"] := by
  decide

theorem controls :
    grammar.outputs {first := .elephant,row := .instr,count := 1} = [] ∧
    grammar.outputs {first := .praise,row := .instr,count := 1,kind := .tat} = [] ∧
    grammar.outputs {first := .praise,row := .dat,count := 2} = [] ∧
    grammar.outputs {first := .tiger,row := .acc,count := 0} = [] ∧
    ((Ending.jas,Status.bha),"supadaḥ") ∉ run {first := .praise,row := .nom,count := 3} ∧
    "supādaḥ" ∉ grammar.outputs {first := .praise,row := .acc,count := 3} := by
  decide

end Panini.Whole.VasuLoss
