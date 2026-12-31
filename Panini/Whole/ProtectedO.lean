import Panini.Whole.Pass
import Panini.Whole.Address
import Panini.Certified.VowelStrength
import Panini.Certified.Opening
import Panini.Certified.Hiatus
import Panini.Certified.Sandhi

/-!
# Which o survives before iti, idam or atra?

A particle comes with its actual final phone. The nominal input is a
regular masculine short-u stem with the part preceding u given. A call
must pick out the token and the singular ending. Test the guṇa proposal
while the s of su is still present. Then remove that s and remember the
cause of the o. The shortening flag tests an excluded source of short u.

Kāśikā and Nyāsa on the causal reading of sambuddhi and the order of
grade and deletion, including vāyu → vāyo. The address graph and su
marker analysis come from Whole.Address.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.108.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.69.htm

Kāśikā on āho iti, vāyo iti / vāyaviti, and vāyo 'tra.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm

The right-hand register records the provenance of iti only. Fix the
graded nominal branch and ordinary saṃhitā, with no extra metrical
options. End at the vowel junction before any tripādī loss of v. Ignore
pitch, pluta and nasalization. Lexical analysis is supplied. Arbitrary
prefixes are preserved without a claim of attestation. Rejection means
outside this o derivation, including other numbers and shortened stems.
-/

namespace Panini.Whole.ProtectedO

open Certified
open Batch.B063 (Count)
open Batch.B126 (Phone)
open Sandhi (Letter basic)

inductive Source where
  | particle (last : Phone)
  | nominal (acts : Address.Acts) (number : Count) (shortened : Bool)

inductive Next where
  | iti (inVeda : Bool)
  | idam
  | atra
  deriving DecidableEq

def Next.onset : Next → Sound
  | .atra => .a
  | _ => .i

def Next.tail : Next → List Letter
  | .iti _ => [basic .t, basic .i]
  | .idam => [basic .d, basic .a, basic .m]
  | .atra => [basic .t, basic .r, basic .a]

def Next.context : Next → Pragrhya.Following
  | .iti false => .nonVedicIti
  | .iti true => .vedicIti
  | _ => .other

structure Request where
  body : List Phone
  source : Source
  next : Next
  connected : Bool := true

def Admissible : Source → Prop
  | .particle x => x = .p .o
  | .nominal g n short => Genitives.Addressee g ∧ n = .sg ∧ short = false

def Domain (q : Request) := q.connected = true ∧ Admissible q.source

def grade (g : Address.Acts) (n : Count) (short : Bool) : VowelStrength.Query :=
  {last := .u, classOfStem := .ghi, right := [.s],
   ending := if Address.singular (Address.call g n) then .sg .sambuddhi else .other,
   history := if short then .shortened107 else .other,
   proposed := VowelStrength.change .o}

def edge : Source → Phone
  | .particle x => x
  | .nominal g n short =>
    if VowelStrength.addressGrade (grade g n short) then .p .o else .p .u

-- connects: Panini.Whole.Address | Panini.Certified.VowelStrength | edge_iff | Derive the o from the addressed token's actual singular ending and original short u.
theorem edge_iff (s : Source) : edge s = .p .o ↔ Admissible s := by
  cases s with
  | particle => rfl
  | nominal g n short =>
    have gr : VowelStrength.Graded (grade g n short) :=
      ⟨.o, .inr (.inl ⟨rfl,rfl⟩), .inl rfl⟩
    have can : VowelStrength.addressGrade (grade g n short) = true ↔
        (Genitives.Addressee g ∧ n = .sg) ∧ short = false := by
      rw [VowelStrength.exactAddressGrade.iff_spec, VowelStrength.addressGradeSpec,
        and_iff_left gr]
      cases short <;> simp [grade, Address.single]
    simp [edge, can, Admissible, and_assoc]

def bare (body : List Phone) (s : Source) : Bool :=
  match s with
  | .particle _ => true
  | .nominal g n _ =>
    let q := Address.call g n
    Address.strip q.affix &&
      LexicalChanges.loss69
        ⟨body,edge s,.neither,.su,Address.singular q,.p .s,[],body ++ [edge s]⟩

def exposed (q : Request) :=
  q.connected && edge q.source == .p .o && bare q.body q.source

-- connects: Panini.Certified.VowelStrength | Panini.Certified.LexicalChanges | exposed_iff | Only a graded vocative with the s of su deleted exposes nominal o at the contact.
theorem exposed_iff (q : Request) : exposed q = true ↔ Domain q := by
  simp only [exposed, Bool.and_eq_true, beq_iff_eq, edge_iff, Domain]
  apply and_iff_left_of_imp
  rintro ⟨_,h⟩
  have e := (edge_iff _).mpr h
  cases hs : q.source with
  | particle => rfl
  | nominal g n short =>
    rw [hs] at h e
    obtain ⟨a,rfl,_⟩ := h
    have sg := (Address.single g .sg).mpr ⟨a,rfl⟩
    simp only [bare,Bool.and_eq_true,Address.stripped,LexicalChanges.exactAddress.iff_spec,
      LexicalChanges.AddressLoss,e,sg]
    exact ⟨rfl,trivial,.inr (.inl rfl),by decide,trivial⟩

def oral : Phone → Pragrhya.Phone
  | .p x => .listed x
  | .aa => .longA
  | .ii => .longI
  | .uu => .longU
  | .rr => .longR

def form (body : List Phone) (s : Source) : Pragrhya.Form :=
  match s with
  | .particle _ => .particle (body.map oral) (oral (edge s))
  | .nominal g n _ =>
    .word (body.map oral) (oral (edge s))
      {ending := if Address.singular (Address.call g n) then .sambuddhi else .other}

def offer (q : Request) (o : Pragrhya.Outcome) :=
  let r : Opening.Request := ⟨form q.body q.source, q.next.context, o⟩
  Opening.licensed .particleO r || Opening.licensed .vocativeO r

/-- An ordinary reading either has positive permission or encounters
    no designation at all. A particle's compulsory marking precludes both. -/
def select (q : Request) (marked : Bool) :=
  if marked then offer q .marked else offer q .plain || !offer q .marked

def particle : Source → Bool
  | .particle _ => true
  | .nominal .. => false

def Permitted (q : Request) (marked : Bool) :=
  if marked then particle q.source = true ∨ q.next = .iti false
  else particle q.source = false

theorem offer_iff (q : Request) (o : Pragrhya.Outcome) (h : Domain q) :
    offer q o = true ↔
      (particle q.source = true ∧ o = .marked) ∨
      (particle q.source = false ∧ q.next = .iti false ∧
        (o = .plain ∨ o = .marked)) := by
  have e := (edge_iff _).mpr h.2
  have c : q.next.context = .nonVedicIti ↔ q.next = .iti false := by
    cases q.next with
    | iti b => cases b <;> decide
    | _ => decide
  simp only [offer, Bool.or_eq_true, Opening.exactParticleO.iff_spec,
    Opening.exactVocativeO.iff_spec, Opening.meaning, Pragrhya.Ground, c]
  cases hs : q.source with
  | particle x =>
    rw [hs] at e
    simp [form, e, oral, particle, Pragrhya.Form.isParticle, Pragrhya.Form.analysis,
      Pragrhya.Form.last]
  | nominal g n short =>
    have a := h.2
    rw [hs] at e a
    have sg := (Address.single g n).mpr ⟨a.1,a.2.1⟩
    simp [form, e, oral, sg, particle, Pragrhya.Form.isParticle, Pragrhya.Form.analysis,
      Pragrhya.Form.last]

theorem select_iff (q : Request) (b : Bool) (h : Domain q) :
    select q b = true ↔ Permitted q b := by
  cases b <;> cases e : particle q.source <;>
    simp [select, Permitted, ← Bool.not_eq_true, offer_iff q _ h, e]
  exact Decidable.em _

/- Feed the exposed phone and the actual index of the next word to 125.
   An open contact tests the joint edit first, then the expansion. -/
def site (q : Request) (b : Bool) : Hiatus.Site :=
  let x : Hiatus.Letter := {value := some (edge q.source)}
  let y := Hiatus.lit q.next.onset
  {c := {Hiatus.hold x y with connected := q.connected},
   position := q.body.length, cause := q.body.length + 1, pragrhya := b}

def lock (q : Request) (b : Bool) := Hiatus.protection (site q b)

theorem lock_iff (q : Request) (b : Bool) (h : Domain q) :
    lock q b = true ↔ b = true := by
  have e := (edge_iff _).mpr h.2
  have trig : Hiatus.AtTrigger (site q b) := by
    refine ⟨h.1,⟨_,rfl,?_⟩,⟨_,rfl,?_⟩,rfl⟩
    · rw [e]
      decide
    · cases q.next <;> decide +revert
  rw [lock,Hiatus.exactProtection.iff_spec,Hiatus.ProtectionSpec,and_iff_right trig]
  simp [site, Hiatus.preserve, Hiatus.hold]

-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | protection_iff | A particle forces hiatus, while a singular address can preserve its o only before non-Vedic iti.
theorem protection_iff (q : Request) (h : Domain q) :
    (∃ b, select q b = true ∧ lock q b = true) ↔
      particle q.source = true ∨ q.next = .iti false := by
  simp only [lock_iff q _ h, exists_eq_right, select_iff q _ h, Permitted, if_true]

def window (q : Request) (z : List Letter) : Sandhi.Window :=
  ⟨.ordinary (edge q.source), basic q.next.onset, q.connected, z⟩

def joint (q : Request) (z : List Letter) :=
  Sandhi.endEng {w := window q z, padaEnd := true}

def expand (q : Request) (z : List Letter) :=
  Sandhi.beforeVowel Sandhi.ec (window q z)

theorem joint_iff (q : Request) (z : List Letter) (h : Domain q) :
    joint q z = true ↔ q.next = .atra ∧ z = [basic .o] := by
  rw [joint, Sandhi.exactEndEng.iff_spec]
  cases hn : q.next <;>
    simp [Sandhi.EndEng,window,h.1,(edge_iff _).mpr h.2,Sandhi.Eng,hn,
      Sandhi.Letter.base,Phone.radical,Next.onset,basic]

theorem expand_iff (q : Request) (z : List Letter) (h : Domain q) :
    expand q z = true ↔ z = [basic .a,basic .v,basic q.next.onset] := by
  have ac : Sandhi.Ac (basic q.next.onset) := .inl (by cases q.next <;> decide +revert)
  rw [expand, Sandhi.exactExpansion.iff_spec]
  simp [Sandhi.BeforeVowel,window,h.1,ac,Sandhi.MapsTo,(edge_iff _).mpr h.2,
    Sandhi.Letter.base,Phone.radical,Sandhi.ecRows]

def span (q : Request) (b : Bool) : Option (List Letter) :=
  let x := Letter.ordinary (edge q.source)
  let y := basic q.next.onset
  let av := [basic .a,basic .v,y]
  if lock q b then some [x,y]
  else if joint q [x] then some [x]
  else if expand q av then some av
  else none

/-- Independent account in terms of source words. -/
def Contact (n : Next) (b : Bool) : List Letter :=
  if b then [basic .o,basic n.onset]
  else if n = .atra then [basic .o] else [basic .a,basic .v,basic .i]

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sandhi | span_eq | Protection defeats both substitutes, and on the open route o plus short a defeats av plus a.
theorem span_eq (q : Request) (b : Bool) (h : Domain q) :
    span q b = some (Contact q.next b) := by
  simp only [span,lock_iff q b h,(edge_iff _).mpr h.2,joint_iff q _ h,
    expand_iff q _ h,show Letter.ordinary (.p .o) = basic .o from rfl,
    and_true,if_true]
  cases b <;> cases q.next <;> rfl

def surface (q : Request) (b : Bool) :=
  q.body.map Letter.ordinary ++ Contact q.next b ++ q.next.tail

def Reading (q : Request) (b : Bool) (o : List Letter) :=
  Domain q ∧ Permitted q b ∧ o = surface q b

def branch (q : Request) (b : Bool) : Option (Bool × List Letter) :=
  if select q b then
    (span q b).map fun z => (b,q.body.map Letter.ordinary ++ z ++ q.next.tail)
  else none

def run (q : Request) : List (Bool × List Letter) :=
  if exposed q then [true,false].filterMap (branch q) else []

theorem checked (q : Request) (b : Bool) (o : List Letter) :
    (b,o) ∈ run q ↔ Reading q b o := by
  by_cases h : Domain q
  · rw [run,if_pos ((exposed_iff _).mpr h),List.mem_filterMap]
    have each (a : Bool) : branch q a = some (b,o) ↔
        Permitted q a ∧ a = b ∧ o = surface q a := by
      unfold branch
      rw [span_eq q a h]
      split
      · rename_i p
        rw [select_iff q a h] at p
        simp [p,surface,eq_comm (a := o)]
      · rename_i p
        rw [select_iff q a h] at p
        simp [p]
    simp only [each]
    constructor
    · rintro ⟨a,_,p,rfl,e⟩
      exact ⟨h,p,e⟩
    · rintro ⟨_,p,e⟩
      exact ⟨b,by cases b <;> simp,p,rfl,e⟩
  · simp [run,exposed_iff,h,Reading]

theorem progress (q : Request) : Domain q ↔ ∃ b o, Reading q b o := by
  constructor
  · intro h
    cases e : particle q.source with
    | true => exact ⟨true,_,h,Or.inl e,rfl⟩
    | false => exact ⟨false,_,h,e,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Request Bool (List Letter) where
  accepts := Domain
  allows := Reading
  run := run
  checked := checked
  progress := progress

-- connects: Panini.Certified.Opening | Panini.Certified.Sandhi | realized | Characterize the full two-word outputs of the o particle and the short-u address by lexical origin and following word.
theorem realized (q : Request) (o : List Letter) :
    o ∈ grammar.outputs q ↔ Domain q ∧
      (((particle q.source = true ∨ q.next = .iti false) ∧ o = surface q true) ∨
       (particle q.source = false ∧ o = surface q false)) := by
  rw [Pass.realizes]
  change (∃ b, Reading q b o) ↔ _
  simp only [Bool.exists_bool, Reading, Permitted, if_true, Bool.false_eq_true, if_false]
  exact (or_comm.trans and_or_left.symm)

theorem distinct (q : Request) : surface q true ≠ surface q false := by
  intro eq
  have len := congrArg List.length eq
  cases hn : q.next <;> simp [surface, Contact, hn] at len

/-- This counts genuinely different strings, irrespective of history. -/
theorem alternatives (q : Request) :
    (∃ u ∈ grammar.outputs q, ∃ v ∈ grammar.outputs q, u ≠ v) ↔
      Domain q ∧ particle q.source = false ∧ q.next = .iti false := by
  simp only [realized]
  constructor
  · rintro ⟨u,⟨h,hu⟩,v,⟨_,hv⟩,ne⟩
    rcases hu with ⟨m,rfl⟩ | ⟨p,rfl⟩ <;> rcases hv with ⟨m',rfl⟩ | ⟨p',rfl⟩
    · exact (ne rfl).elim
    · exact ⟨h,p',m.resolve_left (by simp [p'])⟩
    · exact ⟨h,p,m'.resolve_left (by simp [p])⟩
    · exact (ne rfl).elim
  · rintro ⟨h,p,n⟩
    exact ⟨_,⟨h,.inl ⟨.inr n,rfl⟩⟩,_,⟨h,.inr ⟨p,rfl⟩⟩,distinct q⟩

/-- All scans use finite lists. There are two candidate designations,
    each with at most three ordered contact tests and no re-entry. -/
theorem bounded (q : Request) :
    (run q).length ≤ 2 ∧ (0 < (run q).length ↔ Domain q) := by
  refine ⟨?_,List.length_pos_iff.trans (grammar.productive q).symm⟩
  unfold run
  split
  · exact List.length_filterMap_le (branch q) [true,false]
  · decide

namespace Examples

def wind (n : Next) : Request :=
  {body := [.p .v,.aa,.p .y],source := .nominal ⟨4,[(.call,4)]⟩ .sg false,next := n}

def aho (n : Next) : Request :=
  {body := [.aa,.p .h],source := .particle (.p .o),next := n}

/-- The same address gives vāyo iti and vāyaviti. A Vedic iti or a
    different i-initial word cannot license that protected reading. -/
theorem wind_readings :
    grammar.outputs (wind (.iti false)) =
      [[basic .v,Sandhi.aa,basic .y,basic .o,basic .i,basic .t,basic .i],
       [basic .v,Sandhi.aa,basic .y,basic .a,basic .v,basic .i,basic .t,basic .i]] ∧
    grammar.outputs (wind (.iti true)) =
      [[basic .v,Sandhi.aa,basic .y,basic .a,basic .v,basic .i,basic .t,basic .i]] ∧
    grammar.outputs (wind .idam) =
      [[basic .v,Sandhi.aa,basic .y,basic .a,basic .v,basic .i,basic .d,basic .a,basic .m]] ∧
    grammar.outputs (wind .atra) =
      [[basic .v,Sandhi.aa,basic .y,basic .o,basic .t,basic .r,basic .a]] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem particle_readings :
    grammar.outputs (aho (.iti false)) =
      [[Sandhi.aa,basic .h,basic .o,basic .i,basic .t,basic .i]] ∧
    grammar.outputs (aho .atra) =
      [[Sandhi.aa,basic .h,basic .o,basic .a,basic .t,basic .r,basic .a]] := by
  exact ⟨rfl,rfl⟩

theorem rejected :
    run {wind .atra with source := .nominal ⟨4,[(.call,5)]⟩ .sg false} = [] ∧
    run {wind .atra with source := .nominal ⟨4,[(.call,4)]⟩ .pl false} = [] ∧
    run {wind .atra with source := .nominal ⟨4,[(.call,4)]⟩ .sg true} = [] ∧
    run {aho .atra with source := .particle (.p .a)} = [] ∧
    run {aho .atra with connected := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Panini.Whole.ProtectedO
