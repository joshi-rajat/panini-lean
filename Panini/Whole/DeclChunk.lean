import Panini.Whole.DeclLine

/-!
# Reading one nominal span of a connected line

A proposed cut includes the material contributed by the nominal and its
contact with the short a on its right. After the first mention, the
preceding contact has already accounted for this nominal's initial a.
Restore that a before testing the base, so even an empty stored body can
be valid. Check the phone alphabet on exactly the bodies that have to
pass through a previous contact (DeclLine.Segment).

Use the six ordinary roles of DeclParty. As in DeclClause, take the
verbal number as given. Its agreement condition applies to the agent.
The party indices and positive counts below witness each reading and
carry no lexical or discourse information. DeclParse.body only copies
its cue field. The reader discards this field and assumes no adverb
immediately after the span.
-/
namespace Panini.Whole.DeclChunk
open Batch Grammar Certified
open B063 (Count)
open Paradigm (Gender)
open CaseAssignment (Role)
open VowelClause (size)
open DeclParse (Reading)
open DeclLine (Frame Item Segment)

structure Tag where
  body : String
  gender : Gender
  role : Role
  num : Count
  deriving DecidableEq

def Tag.item (z : Tag) (i : Nat) : Item :=
  ⟨⟨if z.role = .agent then 0 else i+1,size z.num⟩,z.role,z.body,z.gender⟩

def frame (m : Count) : Frame := ⟨0,⟨0,size m⟩⟩

theorem number (m : Count) : Nominal.Numbered (size m) m := by
  cases m <;> simp [Nominal.Numbered,size]

theorem coherent (m : Count) (z : Tag) (i : Nat) :
    DeclParty.Coherent (DeclLine.view (frame m) (z.item i)) ↔
      (z.role = .agent → z.num = m) := by
  have pos (k : Count) : 0 < size k := by cases k <;> decide
  have inj (k : Count) : size k = size m ↔ k = m := by cases k <;> cases m <;> decide
  rcases z with ⟨b,g,r,n⟩
  cases r <;> simp [DeclParty.Coherent,DeclLine.view,frame,Tag.item,pos,inj]

private def restore (first : Bool) (u : String) := if first then u else "a" ++ u

private theorem undo (first : Bool) (b : String) :
    DeclLine.remove first (restore first b) = b := by cases first <;> rfl

private theorem cancel (first : Bool) (b s u : String) :
    restore first b ++ s = restore first u ↔ u = b ++ s := by
  have k : restore first b ++ s = restore first (b ++ s) := by
    cases first
    · exact String.append_assoc ..
    · rfl
  rw [k]
  exact ⟨fun h => by simpa only [undo] using congrArg (DeclLine.remove first) h.symm,
    fun h => by rw [h]⟩

/-- Require the recovered base to agree with the stored body after
restoration. Check agreement only after recovering the role. -/
private def tag? (m : Count) (first : Bool) (r : Reading) : Option Tag :=
  (DeclParty.role? r.cas).bind fun role =>
    let b := DeclLine.remove first r.base
    if restore first b = r.base ∧ (role = .agent → r.num = m) ∧
        (first = false → BodyCount.known b = true) then
      some ⟨b,r.gender,role,r.num⟩
    else none

private theorem tag_iff (m : Count) (first : Bool) (r : Reading) (z : Tag) :
    tag? m first r = some z ↔
      r.base = restore first z.body ∧ r.gender = z.gender ∧
      r.cas = DeclParty.row z.role ∧ r.num = z.num ∧
      (z.role = .agent → z.num = m) ∧
      (first = false → BodyCount.known z.body = true) := by
  rcases r with ⟨b,g,c,n,q⟩
  rcases z with ⟨x,y,t,l⟩
  simp only [tag?,Option.bind_eq_some,DeclParty.role_iff,Option.ite_none_right_eq_some,
    Option.some.injEq,Tag.mk.injEq]
  constructor
  · rintro ⟨role,rfl,⟨e,k,h⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨e.symm,rfl,rfl,rfl,k,h⟩
  · rintro ⟨rfl,rfl,rfl,rfl,k,h⟩
    rw [undo]
    exact ⟨_,rfl,⟨rfl,k,h⟩,rfl,rfl,rfl,rfl⟩

def read (m : Count) (first : Bool) (u : String) : List Tag :=
  Unknown.unique ((DeclParse.body .place (restore first u)).filterMap (tag? m first))

theorem nodup (m : Count) (first : Bool) (u : String) : (read m first u).Nodup :=
  Unknown.nodup _

theorem exact (m : Count) (first : Bool) (u : String) (z : Tag) (i : Nat) :
    z ∈ read m first u ↔ ∃ s, Segment (frame m) first (z.item i) s ∧ u = z.body ++ s := by
  simp only [read,Unknown.mem_unique,List.mem_filterMap,DeclParse.body_iff,tag_iff]
  constructor
  · rintro ⟨⟨b,g,c,n,q⟩,⟨_,v,s,h,e⟩,j,k,l,t,a,w⟩
    simp only at v h e j k l t
    subst b g c n
    exact ⟨s,⟨⟨(coherent m z i).mpr a,v,z.num,number _,h⟩,w⟩,(cancel ..).mp e⟩
  · rintro ⟨s,⟨⟨a,v,n,k,h⟩,w⟩,e⟩
    have j : n = z.num := Construction.number_unique k (number z.num)
    subst n
    exact ⟨⟨restore first z.body,z.gender,DeclParty.row z.role,z.num,.place⟩,
      ⟨rfl,v,s,h,(cancel ..).mpr e⟩,rfl,rfl,rfl,rfl,(coherent m z i).mp a,w⟩

/-- For a continuation that can be handed to the phone pass, the
test can ignore all the remaining characters of that continuation. -/
-- connects: Panini.Whole.DeclLine | Panini.Whole.DeclParse | continuation | The single nominal reader inverts an actual step of the contact pass with any encodable continuation.
theorem continuation (m : Count) (first : Bool) (u : String) (z : Tag) (i : Nat)
    {t : String} (h : BodyCount.known t = true) :
    z ∈ read m first u ↔ u ++ t ∈ DeclLine.add (frame m) first (z.item i) t := by
  rw [exact m first u z i,DeclLine.item,and_iff_right h]
  constructor
  · rintro ⟨s,k,rfl⟩
    exact ⟨s,k,rfl⟩
  · rintro ⟨s,k,e⟩
    have a := congrArg String.data e
    simp only [String.data_append] at a
    exact ⟨s,k,String.ext (List.append_cancel_right a)⟩

variable {m : Count} {first : Bool} {u : String} {z : Tag}

theorem width (h : z ∈ read m first u) :
    ∃ k ∈ DeclParse.widths, u.data.length = z.body.data.length + k := by
  obtain ⟨s,⟨⟨_,_,_,_,p⟩,_⟩,rfl⟩ := (exact m first u z 0).mp h
  exact ⟨_,DeclParse.width _ _ _ _ _ p,by rw [String.data_append,List.length_append]⟩

/-- Each successful cut advances, including a medial noun whose
entire base consists of its already processed initial a. -/
theorem positive (h : z ∈ read m first u) : 0 < u.data.length := by
  obtain ⟨k,a,e⟩ := width h
  have pos : ∀ n ∈ DeclParse.widths, 0 < n := by decide
  rw [e]
  exact Nat.add_pos_right _ (pos k a)

theorem nonempty (h : z ∈ read m first u) : u ≠ "" := by
  intro e
  have p := positive h
  rw [e] at p
  exact Nat.lt_irrefl 0 p

theorem boundaries :
    read .sg true "rāmo" = [⟨"rām",.masc,.agent,.sg⟩] ∧
    read .pl true "rāmo" = [] ∧ read .sg true "o" = [] ∧
    read .sg false "o" = [⟨"",.masc,.agent,.sg⟩] ∧
    read .sg true "aṃo" = [⟨"aṃ",.masc,.agent,.sg⟩] ∧
    read .sg false "ṃo" = [] ∧ read .sg false "" = [] ∧
    read .sg true "devasyā" = [] := by decide +kernel

theorem alternatives :
    ⟨"phal",.neuter,.agent,.du⟩ ∈ read .du true "phalea" ∧
    ⟨"phal",.neuter,.object,.du⟩ ∈ read .du true "phalea" ∧
    read .sg true "phalea" = [⟨"phal",.neuter,.object,.du⟩] ∧
    (read .sg false "ebhyo").length = 5 ∧
    (read .pl false "ebhyo").length = 4 := by decide +kernel

end Panini.Whole.DeclChunk
