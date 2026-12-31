import Panini.Whole.GatiSite
import Panini.Certified.Opening
import Panini.Whole.NearGlide
import Panini.Whole.Pass

/-!
# The particle i against iti at an unlike vowel

Kāśikā 1.4.57 lists both i and iti. The two cādi indices below are local
keys. The same spelling used for a sound imitation or to denote a substance
does not supply this particle reading. Kāśikā 1.1.14 gives i indraṃ paśya.
Nyāsa places it in Vedic usage and reads ekāc as one segment, a vowel.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.14.htm

Near.exactly takes a protection flag. Derive it here for independent
padas in saṃhitā before short a or u. Kāśikā 6.1.125 excludes the optional
route of 127 for a protected final. No pluta, sit, compulsory compound,
other recitation license, pitch or subsequent tripādī. The following
tail is copied. The atra contacts below are predictions, extending the
source's example to a different onset within this restricted setting.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
-/

namespace Panini.Whole.BasisPause
open Certified

inductive Entry where | i | iti
  deriving DecidableEq

structure Query where
  left : Entry
  vedic : Bool
  next : Near.Next
  tail : List Sound
  imitation : Bool := false
  reference : Certified.Particles.Reference := .nonSubstantial

def site (q : Query) : Gati.Site :=
  let s := if q.left = .i then "i" else "iti"
  { word := {item := if q.imitation then .imitation s else .lexeme s,
             classes := [.cadi (if q.left = .i then 1 else 2)], reference := q.reference},
    action := ⟨0,.other "",false⟩, before := true, following := [] }

def Origin (q : Query) := q.imitation = false ∧ q.reference = .nonSubstantial

theorem origin_iff (q : Query) : Gati.cadiCheck (site q) = true ↔ Origin q := by
  rw [Gati.cadi_iff]
  cases e : q.imitation <;> simp [Gati.Listed,site,Origin,e]

def body (q : Query) : List Sound := if q.left = .i then [] else [.i,.t]

def mark (q : Query) :=
  let pre := (body q).map Pragrhya.Phone.listed
  let w := if Gati.cadiCheck (site q) then Pragrhya.Form.particle pre (.listed .i)
           else .word pre (.listed .i) {}
  Opening.licensed .single ⟨w,.other,.marked⟩

-- connects: Panini.Whole.GatiSite | Panini.Certified.Opening | mark_iff | Only the genuine particle consisting of i alone supplies the single-vowel designation.
theorem mark_iff (q : Query) : mark q = true ↔ Origin q ∧ q.left = .i := by
  have v : Pragrhya.Vowel (.listed .i) := by unfold Pragrhya.Vowel; decide +kernel
  rw [mark,Opening.exactSingle.iff_spec]
  by_cases h : Origin q <;> cases e : q.left <;>
    simp [origin_iff,h,e,body,Opening.meaning,Pragrhya.Ground,Pragrhya.Form.sounds,
      Pragrhya.Form.isParticle,Pragrhya.Form.initial,Pragrhya.Form.last,v]

def Domain (q : Query) := Origin q ∧ (q.vedic = true ∨ q.left = .iti)

def offer (q : Query) (a : Near.Action) :=
  Gati.cadiCheck (site q) && (q.vedic || decide (q.left = .iti)) &&
    Near.test {protectedVowel := mark q} q.next a

-- connects: Panini.Certified.Opening | Panini.Whole.NearGlide | offer_iff | Protection removes the y branch while the longer particle retains both actions.
theorem offer_iff (q : Query) (a : Near.Action) :
    offer q a = true ↔ Domain q ∧ (a = .keep ∨ q.left = .iti) := by
  simp only [offer,Bool.and_eq_true,origin_iff,Bool.or_eq_true,decide_eq_true_eq,
    Near.exactly,Domain]
  by_cases h : Origin q <;> cases e : q.left <;> cases a <;>
    simp [Near.Allowed,← Bool.not_eq_true,mark_iff,h,e]

def write (q : Query) (a : Near.Action) :=
  body q ++ (if a = .keep then Sound.i else .y) :: q.next.sym :: q.tail

def run (q : Query) : List (Near.Action × List Sound) :=
  ([Near.Action.keep,.glide].filter (offer q)).map fun a => (a,write q a)

def Reading (q : Query) (a : Near.Action) (z : List Sound) :=
  Domain q ∧ match q.left, a with
    | .i, .keep => z = .i :: q.next.sym :: q.tail
    | .i, .glide => False
    | .iti, .keep => z = .i :: .t :: .i :: q.next.sym :: q.tail
    | .iti, .glide => z = .i :: .t :: .y :: q.next.sym :: q.tail

theorem sound_complete (q : Query) (a : Near.Action) (z : List Sound) :
    (a,z) ∈ run q ↔ Reading q a z := by
  have all (b : Near.Action) : b ∈ [Near.Action.keep,.glide] := by cases b <;> decide
  have mem : (a,z) ∈ run q ↔ offer q a = true ∧ z = write q a := by
    simp only [run,List.mem_map,List.mem_filter,all,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨_,ok,rfl,rfl⟩
      exact ⟨ok,rfl⟩
    · rintro ⟨ok,rfl⟩
      exact ⟨a,ok,rfl,rfl⟩
  rw [mem,offer_iff]
  cases e : q.left <;> cases a <;> simp [Reading,write,body,e,eq_comm (a := z)]

theorem progress (q : Query) : Domain q ↔ ∃ a z, Reading q a z := by
  constructor
  · intro h
    refine ⟨.keep,write q .keep,h,?_⟩
    cases e : q.left <;> simp [write,body,e]
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Query Near.Action (List Sound) :=
  ⟨Domain,Reading,run,sound_complete,progress⟩

/-- One filter over two candidates followed by a single map, with no re-entry. -/
theorem bound (q : Query) : (run q).length ≤ 2 := by
  rw [run,List.length_map]
  exact List.length_filter_le _ _

def probe (e : Entry) : Query := {left := e,vedic := true,next := .a,tail := [.t,.r,.a]}

theorem predictions :
    grammar.outputs (probe .i) = [[.i,.a,.t,.r,.a]] ∧
    grammar.outputs (probe .iti) = [[.i,.t,.i,.a,.t,.r,.a],[.i,.t,.y,.a,.t,.r,.a]] :=
  ⟨rfl,rfl⟩

theorem controls :
    [.y,.a,.t,.r,.a] ∉ grammar.outputs (probe .i) ∧
    run {probe .i with imitation := true} = [] ∧
    run {probe .i with reference := .substance} = [] ∧
    run {probe .i with vedic := false} = [] := by
  rw [predictions.1]
  exact ⟨by decide,rfl,rfl,rfl⟩

end Panini.Whole.BasisPause
