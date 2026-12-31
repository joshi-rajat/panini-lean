import Panini.Whole.FinalKap
import Panini.Certified.FirstAccent
import Panini.Certified.FinalAccent
import Panini.Certified.PitchExceptions

/-!
# Where the accent moves in a two-member bahuvrīhi

We take the joined reading alone. The same two occurrences must pass
the external-referent, nominative, distinctness and residual tests of
2.2.24. In the privative reading the underlying first nominal is
avidyamāna. We assume its abbreviated analysis with vidyamāna elided,
as in the Kāśikā and Bālamanoramā on 2.2.24 and the Nyāsa on ajara.
The one surviving vowel of nañ supplies the accent offset.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm

The Nyāsa on 112 treats the special initial accents as exceptions to
retention of the first member. The Nyāsa on 116 makes the jara group
an exception to the general final accent after nañ, even though the
latter occurs later in the text. Compare amitra and aśatru.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.172.htm

Scope is a priority decision among 6.2.1, 112–116 and the bare nañ
case of 172. The ordinary branch needs an accented first member.
The negative branch admits five disyllabic heads. IAST member keys
count vowel positions before junction, using the slot-preserving
reading of abbreviated nañ. Meanings, lexical pitches, the abbreviated
reading and ordered operands are supplied. The linguistic application
assumes no other competing special accent, samāsānta or change of
vowel count. We do not infer the abbreviation, apply 6.3 lengthening,
derive lexical pitch, resolve 103–110 or su, inflect or recite.
-/

namespace Panini.Whole.DirectionTone

open Certified
open Batch.B023 (Vibhakti)
open FinalAccent (Member Pitch Slot)
open FirstAccent (Contour high)

structure Occurrence where
  id : Nat
  ref : Nat
  vibhakti : Option Vibhakti := some .nom

structure Input where
  a : Occurrence
  b : Occurrence
  x : Member
  y : Member
  target : Nat
  links : List (Nat × Nat × Vibhakti)
  prior : Coordination.Record := []
  sense : FinalAccent.Sense := .other
  name : Bool := false
  comparison : FinalAccent.Comparison := .none
  growth : Bool := false

def firstNominal (i : Input) :=
  if i.x.key = "nañ" then "avidyamāna" else i.x.key

/-- Only FinalKap's structural 2.2.24 gateway is invoked. Its test
ignores spelling and does not run any samāsānta proposal. -/
def source (i : Input) : FinalKap.Input :=
  {left := (⟨i.a.id,firstNominal i,i.a.vibhakti⟩,i.a.ref),
   right := (⟨i.b.id,i.y.key,i.b.vibhakti⟩,i.b.ref),
   target := i.target, links := i.links, prior := i.prior, name := i.name}

def frame (i : Input) : FinalAccent.Frame :=
  {left := i.x, right := i.y, kind := .bahuvrihi,
   leftSense := i.sense, named := i.name, comparison := i.comparison,
   hornGrowthStage := i.growth}

def mark : Pitch → Option Batch.B134.Pitch
  | .low => none
  | .high => high
  | .svarita => some .svarita

def old (i : Input) : Contour := i.x.all.map (fun s => mark s.lexical)

theorem old_length (i : Input) : (old i).length = i.x.all.length := by
  simp [old]

def preserved (i : Input) := old i ++ List.replicate i.y.all.length none

def keep (i : Input) : Bool :=
  FirstAccent.run FirstAccent.possessive .retain
    ⟨{first := i.x.key,second := i.y.key,kind := .bahuvrihi},
     old i,i.y.all.length,preserved i⟩

theorem keep_iff (i : Input) :
    keep i = true ↔ ∃ t, some t ∈ old i := by
  rw [keep,FirstAccent.exactPossessive.iff_spec]
  simp [FirstAccent.Possessive,FirstAccent.Event,FirstAccent.Realizes,
    FirstAccent.Preserved,FirstAccent.low_iff,preserved]

def negatives := ["jara","mara","mitra","mṛta","śatru"]

/-- SLP1 only at the interface to PitchExceptions. -/
def slp (s : String) :=
  if s = "mṛta" then "mfta" else if s = "śatru" then "Satru" else s

def bare (i : Input) : PitchExceptions.Form :=
  {left := "naY", first := "a", right := slp i.y.key, kind := .bahu}

def endTone (i : Input) : Batch.B132.Pattern :=
  Batch.B132.acute (i.x.all.length + i.y.rest.length) 0

def general (i : Input) :=
  PitchExceptions.lastWithEnding ⟨bare i,endTone i⟩

def Widths (i : Input) :=
  i.x.all.length = Batch.B134.width i.x.key ∧
  i.y.all.length = Batch.B134.width i.y.key

private theorem two (s : String) (h : s ∈ negatives) :
    Batch.B134.width s = 2 ∧ Batch.B143.vowels (slp s) = 2 := by
  simp [negatives] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem offsets (i : Input) (w : Widths i) (n : i.x.key = "nañ")
    (y : i.y.key ∈ negatives) :
    i.x.all.length = 1 ∧ i.y.rest.length = 1 ∧ PitchExceptions.total (bare i) = 3 := by
  obtain ⟨h₁,h₂⟩ := two _ y
  have a := w.1
  have b := w.2
  rw [n] at a
  rw [h₁] at b
  simp only [Member.all,List.length_cons] at b
  refine ⟨a,by omega,?_⟩
  change 1 + Batch.B143.vowels (slp i.y.key) + 0 = 3
  rw [h₂]

theorem licensed_general (i : Input) (w : Widths i) (n : i.x.key = "nañ")
    (y : i.y.key ∈ negatives) : general i = true := by
  obtain ⟨a,b,c⟩ := offsets i w n y
  rw [general,PitchExceptions.exactWithEnding.iff_spec]
  refine ⟨⟨rfl,.inl rfl⟩,?_⟩
  simp [PitchExceptions.EndCompound,PitchExceptions.High,c,endTone,a,b]

/-- Admission is independent of the winning site and the proposed output. -/
def Domain (i : Input) :=
  FinalKap.Valid (source i) ∧ Widths i ∧ i.x.key ≠ "su" ∧
    (if i.x.key = "nañ" then i.y.key ∈ negatives else ∃ t, some t ∈ old i)

def eligible (i : Input) :=
  FinalKap.valid (source i) &&
  i.x.all.length == Batch.B134.width i.x.key &&
  i.y.all.length == Batch.B134.width i.y.key &&
  i.x.key != "su" &&
  (if i.x.key = "nañ" then negatives.contains i.y.key && general i else keep i)

theorem admission (i : Input) : eligible i = true ↔ Domain i := by
  simp only [eligible,Domain,Widths,Bool.and_eq_true,FinalKap.valid_iff,beq_iff_eq,
    bne_iff_ne,and_assoc]
  by_cases n : i.x.key = "nañ"
  · simp only [if_pos n,Bool.and_eq_true,List.contains_iff_mem]
    exact ⟨fun ⟨g,a,b,s,y,_⟩ => ⟨g,a,b,s,y⟩,
      fun ⟨g,a,b,s,y⟩ => ⟨g,a,b,s,y,licensed_general i ⟨a,b⟩ n y⟩⟩
  · simp only [if_neg n,keep_iff]

/-! Competing grounds that license the same initial accent are merged.
The candidate is tested as an entire score, including suppression of every
old first-member mark. -/

def raised (i : Input) := FinalAccent.score (frame i) .rightFirst

def special (i : Input) : Bool :=
  let q : FinalAccent.Query := ⟨frame i,raised i⟩
  FinalAccent.run .rightFirst FinalAccent.earMark q ||
  FinalAccent.run .rightFirst (FinalAccent.asName ["karṇa"]) q ||
  FinalAccent.run .rightFirst (FinalAccent.asName ["kaṇṭha","pṛṣṭha","grīvā","jaṅghā"]) q ||
  FinalAccent.run .rightFirst FinalAccent.horn q ||
  FinalAccent.run .rightFirst (FinalAccent.after "nañ" ["jara","mara","mitra","mṛta"]) q

def Naming (i : Input) := i.name = true ∨ i.comparison ≠ .none

def Special (i : Input) :=
  (i.y.key = "karṇa" ∧ (i.sense = .colour ∨ i.sense = .livestockMark)) ∨
  (i.y.key = "karṇa" ∧ Naming i) ∨
  ((i.y.key = "kaṇṭha" ∨ i.y.key = "pṛṣṭha" ∨ i.y.key = "grīvā" ∨ i.y.key = "jaṅghā") ∧
    Naming i) ∨
  (i.y.key = "śṛṅga" ∧ (i.growth = true ∨ Naming i)) ∨
  (i.x.key = "nañ" ∧
   (i.y.key = "jara" ∨ i.y.key = "mara" ∨ i.y.key = "mitra" ∨ i.y.key = "mṛta"))

theorem special_iff (i : Input) : special i = true ↔ Special i := by
  simp only [special,Bool.or_eq_true,FinalAccent.exactEarMark.iff_spec,
    FinalAccent.exactEarName.iff_spec,FinalAccent.exactNeck.iff_spec,
    FinalAccent.exactHorn.iff_spec,FinalAccent.exactNegative.iff_spec,
    FinalAccent.Assign,FinalAccent.pattern_iff,raised,frame,Special,Naming,
    and_true,true_and,or_assoc]

def fromTone : Batch.B132.Tone → Option Batch.B134.Pitch
  | .low => none
  | .udatta => high
  | .svarita => some .svarita

def onset (i : Input) := (raised i).map mark
def last (i : Input) := (endTone i).map fromTone

private theorem flat (xs : List Slot) :
    (FinalAccent.mute xs).map mark = List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change none :: (FinalAccent.mute xs).map mark = _
    rw [ih,List.length_cons,List.replicate_succ]

theorem onset_score (i : Input) : onset i =
    List.replicate i.x.all.length none ++ high :: List.replicate i.y.rest.length none := by
  simp only [onset,raised,FinalAccent.score,List.map_append,List.map_cons,flat,frame,mark]

theorem last_score (i : Input) : last i =
    List.replicate (i.x.all.length + i.y.rest.length) none ++ [high] := by
  simp [last,endTone,Batch.B132.acute,Batch.B132.lows,List.map_replicate,fromTone]

inductive Site where
  | inherited | rightInitial | compoundFinal
  deriving DecidableEq

def resolve (i : Input) : Site × Contour :=
  if special i then (.rightInitial,onset i)
  else if i.x.key = "nañ" then (.compoundFinal,last i)
  else (.inherited,preserved i)

def derive (i : Input) := if eligible i then [resolve i] else []

/-- Independent, slotwise specification. Every branch fixes the primary
pitch of the entire compound. The negative evidence in the two defaults
refers to the lexical and semantic grounds alone. -/
def Outcome (i : Input) (t : Site) (o : Contour) : Prop :=
  Domain i ∧ match t with
  | .rightInitial => Special i ∧
      ∃ l r, FirstAccent.Low l i.x.all.length ∧ FirstAccent.Low r i.y.rest.length ∧
        o = l ++ high :: r
  | .compoundFinal => ¬Special i ∧ i.x.key = "nañ" ∧
      FirstAccent.AtEnd (old i) i.y.all.length o
  | .inherited => ¬Special i ∧ i.x.key ≠ "nañ" ∧
      FirstAccent.Preserved (old i) i.y.all.length o

private theorem last_iff (i : Input) (o : Contour) :
    FirstAccent.AtEnd (old i) i.y.all.length o ↔ o = last i := by
  have h : i.y.all.length = i.y.rest.length + 1 := rfl
  simp [FirstAccent.AtEnd,FirstAccent.low_iff,h,old_length,last_score,← Nat.add_assoc]

-- connects: Panini.Certified.FirstAccent | Panini.Certified.FinalAccent | complete | Compute exactly when a qualified external-referent compound loses first-member accent to the ear, name, horn or negative prescriptions, retaining all other vowel positions.
theorem complete (i : Input) (t : Site) (o : Contour) :
    (t,o) ∈ derive i ↔ Outcome i t o := by
  by_cases d : Domain i
  · by_cases s : Special i
    · cases t <;> simp [derive,admission,d,resolve,special_iff,s,Outcome,
        FirstAccent.low_iff,onset_score]
    · by_cases n : i.x.key = "nañ" <;> cases t <;>
        simp [derive,admission,d,resolve,special_iff,s,n,Outcome,last_iff,
          FirstAccent.Preserved,FirstAccent.low_iff,preserved]
  · simp [derive,admission,d,Outcome]

theorem progress (i : Input) (h : Domain i) :
    Outcome i (resolve i).1 (resolve i).2 := by
  rw [← complete]
  simp [derive,admission,h]

def grammar : Pass Input Site Contour where
  accepts := Domain
  allows := Outcome
  run := derive
  checked := complete
  progress i := ⟨fun h => ⟨_,_,progress i h⟩,fun ⟨_,_,h⟩ => h.1⟩

/-- Two acyclic decisions, one general proposal and at most five
special probes. All traversals are structural on finite input lists. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 1 := by
  change (derive i).length ≤ 1
  unfold derive
  split <;> simp

theorem width_preserved (i : Input) (o : Contour) (h : o ∈ grammar.outputs i) :
    o.length = Batch.B134.width i.x.key + Batch.B134.width i.y.key := by
  obtain ⟨t,ht⟩ := (grammar.realizes i o).mp h
  change Outcome i t o at ht
  have d := ht.1
  have u := (complete i t o).mpr ht
  simp only [derive,if_pos ((admission i).mpr d),List.mem_singleton] at u
  have e : o = (resolve i).2 := congrArg Prod.snd u
  rw [e,← d.2.1.1,← d.2.1.2]
  have hy : i.y.all.length = i.y.rest.length + 1 := rfl
  unfold resolve
  split
  · simp [onset_score,hy]
  · split
    · simp [last_score,hy,Nat.add_assoc]
    · simp [preserved,old_length]

private theorem peak (i : Input) (d : Domain i) :
    (resolve i).2[i.x.all.length]? = some high ↔ Special i := by
  by_cases s : Special i
  · simp [resolve,special_iff,s,onset_score,List.getElem?_append_right]
  · by_cases n : i.x.key = "nañ"
    · have h := d.2.2.2
      rw [if_pos n] at h
      obtain ⟨x,y,_⟩ := offsets i d.2.1 n h
      simp [resolve,special_iff,s,n,last_score,x,y]
    · have e : i.y.all.length = i.y.rest.length + 1 := rfl
      simp [resolve,special_iff,s,n,preserved,e,List.replicate_succ,
        List.getElem?_append_right,old_length]

/-- Erase the explanation. A peak at the first vowel of the second
member still recovers exactly the special grounds, even in a negative
compound where the ordinary accent also belongs to the second member. -/
-- connects: Panini.Certified.FinalAccent | Panini.Certified.PitchExceptions | visible_iff | Distinguish a lexical or semantic initial override from the licensed final accent of a bare negative bahuvrīhi by inspecting only the boundary vowel in a generated reading.
theorem visible_iff (i : Input) :
    (∃ o ∈ grammar.outputs i, o[i.x.all.length]? = some high) ↔ Domain i ∧ Special i := by
  by_cases d : Domain i
  · simp [Pass.outputs,grammar,derive,admission,d,peak i d]
  · simp [Pass.outputs,grammar,derive,admission,d]

/-! Examples use the Kāśikā's words. The ordinary first-member tones
in the contrasts follow the Nyāsa. Right lexical tones never determine
the decision in this window. -/

private def word (s : String) (p : Pitch) (ps : List Pitch) : Member :=
  ⟨s,{lexical := p},ps.map (fun t => {lexical := t})⟩

private def pair (x y : Member) : Input :=
  {a := {id := 1,ref := 4}, b := {id := 2,ref := 4}, x, y,
   target := 8,links := [(4,8,.gen)]}

private def ear := word "karṇa" .high [.low]
private def dark := word "kṛṣṇa" .low [.high]
private def thick := word "sthūla" .low [.high]
private def blue := word "nīla" .high [.low]
private def neg := word "nañ" .high []
private def throat := word "kaṇṭha" .low [.high]
private def horn := word "śṛṅga" .high [.low]
private def blackEar : Input := {pair dark ear with sense := .colour}
private def friend := pair neg (word "mitra" .low [.high])
private def enemy := pair neg (word "śatru" .high [.low])

theorem ear_controls :
    derive blackEar = [(.rightInitial,[none,none,high,none])] ∧
    derive {pair (word "dātra" .high [.low]) ear with sense := .livestockMark} =
      [(.rightInitial,[none,none,high,none])] ∧
    derive {pair thick ear with sense := .shape} =
      [(.inherited,[none,high,none,none])] ∧
    derive {pair (word "go" .high []) ear with comparison := .firstStandard} =
      [(.rightInitial,[none,high,none])] := by decide +kernel

theorem naming_controls :
    derive {pair blue throat with sense := .colour,name := true} =
      [(.rightInitial,[none,none,high,none])] ∧
    derive {pair blue throat with sense := .colour} =
      [(.inherited,[high,none,none,none])] ∧
    derive {pair (word "maṇi" .high [.low]) ear with name := true} =
      [(.rightInitial,[none,none,high,none])] := by decide +kernel

theorem horn_controls :
    derive {pair (word "udgata" .low [.low,.high]) horn with growth := true} =
      [(.rightInitial,[none,none,none,high,none])] ∧
    derive {pair thick horn with sense := .shape} =
      [(.inherited,[none,high,none,none])] := by decide +kernel

theorem negative_controls :
    general friend = true ∧ general enemy = true ∧
    derive friend = [(.rightInitial,[none,high,none])] ∧
    derive enemy = [(.compoundFinal,[none,none,high])] ∧
    [none,none,high] ∉ grammar.outputs friend ∧
    [none,high,none] ∉ grammar.outputs enemy := by decide +kernel

theorem reject :
    derive {blackEar with links := [(4,8,.nom)]} = [] ∧
    derive {friend with b := {id := 1,ref := 4}} = [] ∧
    derive {blackEar with y := word "karṇa" .high []} = [] ∧
    derive {enemy with a := {id := 1,ref := 4,vibhakti := none}} = [] := by
  decide +kernel

end Panini.Whole.DirectionTone
