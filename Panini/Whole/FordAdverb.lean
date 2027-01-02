import Panini.Whole.FordJoined
import Panini.Whole.DrinkGrade

/-!
# A fourth word after the seeing verb

Extend the three connected words of FordJoined at the actual final i of
paśyati. The additional input is an ordinary locative analysis for atra
(place, etad) or adhunā (present time, idam). Take the short-a-initial
outputs only, as in DrinkGrade. The time analysis can also produce etarhi
and idānīm, outside this junction. Require continuous speech, with the
ordinary unmarked conditions of DrinkGrade for these independent words.

The output is unaccented at the stage of DrinkGrade.splice, *before*
any additional consonant doubling at the new contact. The counts compare
strings in a product of the two local inventories. They do not assign
every pair of choices at ī + a and i + a to any one teacher. These are
constructed tests, without claims about attestation or discourse deixis.

Kāśikā on 5.3.5 and 10 (a with tral), 5.3.17 (adhunā), and 6.1.77
and 127 (yaṇ and retention of short i). See FordSight and FordContact
for the seeing event, the ford reading and the two preceding contacts.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
-/

namespace Panini.Whole.FordAdverb
open Batch Certified
open ToolRivals (Input)
open FordSight (Event Good)
open DrinkGrade (Cue)

structure Request where
  cue : Cue
  host : Adverbs.Host
  origin : B084.Case := .loc
  connected : Bool := true

def sourceHost : Cue → Adverbs.Host
  | .place => .named .etad
  | .time => .named .idam

def Suitable (a : Request) :=
  a.connected = true ∧ a.origin = .loc ∧ a.host = sourceHost a.cue

instance (a : Request) : Decidable (Suitable a) := by unfold Suitable; infer_instance

/-- Check the supplied host and case against the suffix and stem
analysis for place, or against the whole temporal word. -/
def grant (a : Request) (r : B126.Form) : Bool :=
  a.connected && match a.cue with
  | .place =>
    Adverbs.test Adverbs.fromLocative ⟨(a.host,a.origin),.tral⟩ &&
    Adverbs.test (Adverbs.defaultStem .etad "a") ⟨(a.host,.known .tral),"a"⟩ &&
    (Ru.spell r == String.join B109.Affix.tral.sounds)
  | .time =>
    Adverbs.test (Adverbs.proximalChannel .dhuna)
      ⟨⟨a.host,a.origin,.ordinary,.otherTime⟩,(.dhuna,"a" ++ Ru.spell r)⟩

def rights (a : Request) := (DrinkGrade.right a.cue).filter (grant a)

theorem grant_iff (a : Request) :
    grant a (DrinkGrade.rest a.cue) = true ↔ Suitable a := by
  cases c : a.cue with
  | place =>
    have ok : Adverbs.inherited (.named .etad) := by unfold Adverbs.inherited; decide
    have tr : Ru.spell (DrinkGrade.rest .place) = String.join B109.Affix.tral.sounds := rfl
    simp [grant,c,Adverbs.exactLocative.iff_spec,Adverbs.exactEtadDefault.iff_spec,
      Adverbs.locativeLicense,Adverbs.inSection,Suitable,sourceHost,tr]
    by_cases h : a.host = .named .etad <;> simp [h,ok]
  | time =>
    have dh : "a" ++ Ru.spell (DrinkGrade.rest .time) = "adhunā" := rfl
    simp [grant,c,Adverbs.exactAdhuna.iff_spec,Adverbs.thisTime,Adverbs.timeLocative,
      Suitable,sourceHost,dh]

theorem rights_eq (a : Request) :
    rights a = if Suitable a then [DrinkGrade.rest a.cue] else [] := by
  rw [rights,(DrinkGrade.source a.cue).1]
  simp [List.filter_cons,grant_iff]

def finish (a : Request) (z : String) :=
  (DrinkGrade.cut z).toList.flatMap fun q =>
    (rights a).flatMap fun r => DrinkGrade.splice ⟨q.1,q.2,r⟩

def run (b : Bool) (xs : List Input) (e : Event) (a : Request) :=
  (FordJoined.run b xs e).flatMap (finish a)

def Ready (z : String) := ∃ u : List Char, z = String.mk (u ++ ['i'])

/-- Neither the subject junction nor the object nasal modifies the
final vowel. No extra assumption about the result of joining is needed. -/
theorem read_ready {z i p} (j : FordContact.read z = some (i,p)) : Ready z := by
  obtain ⟨_,r,d,n,_,_,eq⟩ := (FordContact.object_iff ..).mp ((FordContact.reader ..).mp j)
  rw [show "śyati".data = "śyat".data ++ ['i'] from rfl, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc] at eq
  exact ⟨_,String.ext eq⟩

theorem ready {b xs e z} (h : z ∈ FordJoined.run b xs e) : Ready z := by
  obtain ⟨_,p,j,_⟩ := (FordJoined.recovered ..).mp h
  exact read_ready j

def ending (c : Cue) (glide : Bool) :=
  (if glide then 'y' else 'i') :: (match c with
    | .place => "atra".data
    | .time => "adhunā".data)

def write (c : Cue) (glide : Bool) (z : String) :=
  String.mk (z.data.dropLast ++ ending c glide)

theorem finish_eq (a : Request) {z} (h : Ready z) :
    finish a z = if Suitable a then [write a.cue false z,write a.cue true z] else [] := by
  obtain ⟨u,rfl⟩ := h
  have cut : DrinkGrade.cut (String.mk (u ++ ['i'])) = some (String.mk u,.high) := by
    simp [DrinkGrade.cut]
  rw [finish,cut,rights_eq]
  split
  · simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      DrinkGrade.splice_eq,(DrinkGrade.source a.cue).2.1]
    cases a.cue <;> simp [write] <;> rfl
  · rfl

theorem finish_iff (a : Request) {z} (h : Ready z) (w : String) :
    w ∈ finish a z ↔ Suitable a ∧ ∃ g, w = write a.cue g z := by
  rw [finish_eq a h]
  simp [List.mem_ite_nil_right,Bool.exists_bool]

theorem via_iff (b : Bool) (xs : List Input) (e : Event) (a : Request) (w : String) :
    w ∈ run b xs e a ↔ Suitable a ∧ ∃ z ∈ FordJoined.run b xs e, ∃ g, w = write a.cue g z := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨z,h,j⟩
    obtain ⟨s,r⟩ := (finish_iff a (ready h) w).mp j
    exact ⟨s,z,h,r⟩
  · rintro ⟨s,z,h,r⟩
    exact ⟨z,h,(finish_iff a (ready h) w).mpr ⟨s,r⟩⟩

-- connects: Panini.Whole.FordJoined | Panini.Whole.DrinkGrade | run_iff | Both earlier junctions preserve the vowel consumed by the final adverb contact.
theorem run_iff (b : Bool) (xs : List Input) (e : Event) (a : Request) (w : String) :
    w ∈ run b xs e a ↔ Suitable a ∧ ∃ z, FordJoined.Reading b xs e z ∧
      ∃ g, w = write a.cue g z := by
  simp only [via_iff,FordJoined.exact]

/-! ## Inversion at the new right edge

The right-to-left reader does not receive an expected adverb, item or
object. Replay of the proposed ending checks its entire spelling. -/

def restore (c : Cue) (x : Char) (ys : List Char) : Cue × Bool × String :=
  (c,x == 'y',String.mk (ys.reverse ++ ['i']))

def guess : List Char → Option (Cue × Bool × String)
  | 'a' :: 'r' :: 't' :: 'a' :: x :: ys => some (restore .place x ys)
  | 'ā' :: 'n' :: 'u' :: 'h' :: 'd' :: 'a' :: x :: ys => some (restore .time x ys)
  | _ => none

def peel (w : String) :=
  (guess w.data.reverse).filter fun (c,g,z) => write c g z == w

theorem inverse {z} (h : Ready z) (c : Cue) (g : Bool) :
    peel (write c g z) = some (c,g,z) := by
  obtain ⟨u,rfl⟩ := h
  have k : guess (write c g (String.mk (u ++ ['i']))).data.reverse =
      some (c,g,String.mk (u ++ ['i'])) := by
    simp only [write,List.dropLast_concat,List.reverse_append]
    cases c <;> cases g <;>
      simp [ending,show "atra".data = ['a','t','r','a'] from rfl,
        show "adhunā".data = ['a','d','h','u','n','ā'] from rfl,guess,restore]
  simp [peel,k]

theorem distinguish {z z' c c' g g'} (h : Ready z) (h' : Ready z')
    (k : write c g z = write c' g' z') : c = c' ∧ g = g' ∧ z = z' := by
  have eq := congrArg peel k
  simpa only [inverse h,inverse h',Option.some.injEq,Prod.mk.injEq] using eq

def read (w : String) :=
  (peel w).bind fun (c,g,z) =>
    (FordContact.read z).map fun (i,p) => (c,g,i,p)

theorem reader (w : String) (c : Cue) (g : Bool) (i : Gomati.Item) (p : String) :
    read w = some (c,g,i,p) ↔
      ∃ z, FordContact.read z = some (i,p) ∧ w = write c g z := by
  constructor
  · simp only [read,Option.bind_eq_some,Option.map_eq_some']
    rintro ⟨⟨d,j,z⟩,k,⟨m,q⟩,r,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ : d = c ∧ j = g ∧ m = i ∧ q = p := by
      simpa only [Prod.mk.injEq] using h
    simp only [peel,Option.filter_eq_some,beq_iff_eq] at k
    exact ⟨z,r,k.2.symm⟩
  · rintro ⟨z,r,rfl⟩
    simp [read,inverse (read_ready r),r]

theorem recovered (b : Bool) (xs : List Input) (e : Event) (a : Request) (w : String) :
    w ∈ run b xs e a ↔ Suitable a ∧ Good e ∧ ∃ g p,
      read w = some (a.cue,g,e.evidence.item,p) ∧ (p ++ "a") ∈ FordScene.stems b xs := by
  simp only [via_iff,FordJoined.recovered,FordJoined.Recover,reader]
  constructor
  · rintro ⟨s,z,⟨k,p,h,n⟩,g,r⟩
    exact ⟨s,k,g,p,⟨z,h,r⟩,n⟩
  · rintro ⟨s,k,g,p,⟨z,h,r⟩,n⟩
    exact ⟨s,z,⟨k,p,h,n⟩,g,r⟩

/-! ## Comparing the river and conventional analyses

Extend only the distinct three-word spellings added by the river option.
Reconstruction proves that none of these additions can be hidden by a
different analysis producing a different three-word spelling. -/

def extras (xs : List Input) (e : Event) (a : Request) :=
  (FordJoined.extras xs e).flatMap (finish a)

private theorem prior (xs : List Input) (e : Event) (z : String) :
    z ∈ FordJoined.extras xs e ↔ z ∈ FordJoined.run true xs e ∧
      z ∉ FordJoined.run false xs e := by
  rw [FordJoined.visible_iff,FordJoined.extra_iff,FordContact.joined]

theorem difference (xs : List Input) (e : Event) (a : Request) (w : String) :
    w ∈ extras xs e a ↔ w ∈ run true xs e a ∧ w ∉ run false xs e a := by
  rw [extras,List.mem_flatMap,via_iff,via_iff]
  constructor
  · rintro ⟨z,h,j⟩
    obtain ⟨u,v⟩ := (prior ..).mp h
    obtain ⟨s,g,rfl⟩ := (finish_iff a (ready u) w).mp j
    refine ⟨⟨s,z,u,g,rfl⟩,?_⟩
    rintro ⟨_,y,t,k,q⟩
    exact v ((distinguish (ready u) (ready t) q).2.2.symm ▸ t)
  · rintro ⟨⟨s,z,h,g,rfl⟩,n⟩
    exact ⟨z,(prior ..).mpr ⟨h,fun t => n ⟨s,z,t,g,rfl⟩⟩,
      (finish_iff a (ready h) _).mpr ⟨s,g,rfl⟩⟩

def Visible (xs : List Input) (e : Event) (a : Request) :=
  Suitable a ∧ Good e ∧ FordScene.Visible xs

theorem visible_iff (xs : List Input) (e : Event) (a : Request) (w : String) :
    (w ∈ run true xs e a ∧ w ∉ run false xs e a) ↔
      Visible xs e a ∧ ∃ g, read w = some (a.cue,g,e.evidence.item,"avatār") := by
  rw [← difference,extras,List.mem_flatMap]
  simp only [Visible,reader]
  constructor
  · rintro ⟨z,h,j⟩
    obtain ⟨s,g,r⟩ := (finish_iff a (ready ((prior ..).mp h).1) w).mp j
    obtain ⟨v,t⟩ := (FordJoined.visible_iff ..).mp h
    exact ⟨⟨s,v⟩,g,z,(FordContact.reader ..).mpr t,r⟩
  · rintro ⟨⟨s,v⟩,g,z,h,r⟩
    exact ⟨z,(FordJoined.visible_iff ..).mpr ⟨v,(FordContact.reader ..).mp h⟩,
      (finish_iff a (read_ready h) w).mpr ⟨s,g,r⟩⟩

private theorem count {a : Request} (s : Suitable a) (l : List String)
    (h : ∀ z ∈ l, Ready z) (nd : l.Nodup) :
    (l.flatMap (finish a)).Nodup ∧ (l.flatMap (finish a)).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    have hz := h z (List.mem_cons_self ..)
    have ht : ∀ y ∈ l, Ready y := fun y u => h y (.tail _ u)
    obtain ⟨u,k⟩ := ih ht t
    have fresh (g : Bool) : write a.cue g z ∉ l.flatMap (finish a) := by
      intro m
      obtain ⟨y,j,r⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,q⟩ := (finish_iff a (ht y j) _).mp r
      exact n ((distinguish hz (ht y j) q).2.2.symm ▸ j)
    have distinct : write a.cue false z ≠ write a.cue true z :=
      fun q => Bool.false_ne_true (distinguish hz hz q).2.1
    simp [finish_eq a hz,s,k,fresh,distinct,u,Nat.mul_add]

theorem twelve_or_zero (xs : List Input) (e : Event) (a : Request) :
    (extras xs e a).Nodup ∧
      ((Visible xs e a ∧ (extras xs e a).length = 12) ∨
       (¬ Visible xs e a ∧ extras xs e a = [])) := by
  by_cases h : Visible xs e a
  · obtain ⟨nd,k⟩ := count h.1 (FordJoined.extras xs e)
      (fun _ j => ready ((prior ..).mp j).1) (Unknown.nodup _)
    obtain ⟨_,q⟩ | ⟨n,_⟩ := FordJoined.six_or_zero xs e
    · exact ⟨nd,.inl ⟨h,k.trans (by rw [q])⟩⟩
    · exact False.elim (n h.2)
  · have q : extras xs e a = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ t =>
      h ((visible_iff ..).mp ((difference ..).mp t)).1
    exact ⟨by simp [q],.inr ⟨h,q⟩⟩

def here : Request := {cue := .place, host := .named .etad}
def now : Request := {cue := .time, host := .named .idam}

open FordScene (river other conventional)
open FordSight (sample)

/-- Both new junctions with the same antecedent, and the other
object with the tree subject and a doubled t at the first junction. -/
theorem examples :
    "gomatyavatāraṃpaśyatyatra" ∈ run true [river] (sample .cow) here ∧
    "gomatyavatāraṃpaśyatiatra" ∈ run true [river] (sample .cow) here ∧
    "gomatiavatārampaśyatiadhunā" ∈ run true [river] (sample .cow) now ∧
    "vṛkṣavattyavastāraṃpaśyatyadhunā" ∈ run false [river,other] (sample .tree) now ∧
    read "vṛkṣavattyavastāraṃpaśyatyadhunā" = some (.time,true,.tree,"avastār") ∧
    read "gomatiavatārampaśyatiadhunā" = some (.time,false,.cow,"avatār") := by
  decide +kernel

theorem controls :
    read "gomatyavatāraṃpaśyatyatra" = some (.place,true,.cow,"avatār") ∧
    read "gomatyavatāraṃpaśyatvatra" = none ∧
    read "gomatyavatāraṃpaśyatātra" = none ∧
    read "gomatyavatāranpaśyatyatra" = none ∧
    run true [river] (sample .cow) {here with host := .named .idam} = [] ∧
    run true [river] (sample .cow) {now with origin := .acc} = [] ∧
    run true [river] (sample .cow) {here with connected := false} = [] ∧
    run true [river] {sample .cow with patient := ⟨7,2⟩} now = [] ∧
    "gomatyavatāraṃpaśyatyatra" ∈ run false [river,conventional] (sample .cow) here ∧
    extras [river,conventional] (sample .cow) here = [] := by
  repeat' first | apply And.intro | decide +kernel

end Panini.Whole.FordAdverb
