import Panini.Whole.Promotion

/-!
# Projecting relations from an event before case is known

The focus is a participant, not a proposed grammatical role. The first
three source readings and the eight recipient readings below form two
families of tests. The separate anger construction also has its own
compulsory replacement, handled by Promotion. This module reports the
role candidates supported by the supplied facts. It does not infer a
lexical sense from unrestricted text.
-/

namespace Panini.Whole.Participants
open Batch Designation Certified.Relations
open Promotion (Event Linked)
open Certified.CaseAssignment (Role)
open B063 (Case Count)

structure Data where
  a : Event
  appearances : Record := []
  enquiries : List Enquiry := []
  time : Nat := 0
  cues : List Cue := []

def First (d : Data) :=
  ∃ x, Principal d.a.scene x ∧ ∃ pre : Record, ∃ ss tail,
    d.appearances = pre ++ (x,ss) :: tail ∧ x ∉ pre.map Prod.fst ∧ d.a.focus ∈ ss

def Source (d : Data) :=
  d.a.focus ∈ d.a.scene.participants ∧
    ((d.a.sense = .study ∧ d.a.discipline ∧ Linked d.a .taughtBy) ∨
     (d.a.sense = .birth ∧ (Linked d.a .material ∨ Linked d.a .assistingCause)) ∨
     (d.a.root = .bhu ∧ d.a.sense = .manifestation ∧ First d))

def fromSource (d : Data) :=
  let q := d.a.atRole .apadana
  instructor q || origin q || manifest (q,d.appearances)

-- coverage: 1.4.29 | source_iff | Only disciplined study and an actual teacher link from a principal participant count.
-- coverage: 1.4.30 | source_iff | Either kind of birth cause can give the source, with an edge for this event.
-- coverage: 1.4.31 | source_iff | At manifestation, use the first recorded set of sites for the same participant.
theorem source_iff (d : Data) : fromSource d = true ↔ Source d := by
  simp only [fromSource,Bool.or_eq_true,exactInstructor.iff_spec,exactOrigin.iff_spec,
    exactAppearance.iff_spec,instructorSpec,originSpec,manifestSpec,Receives,By,Source,
    First,Linked,Event.atRole,and_true]
  constructor
  · rintro ((⟨u,v,w,p⟩ | ⟨u,v,p⟩) | ⟨u,v,w,p⟩)
    · exact ⟨p,.inl ⟨u,v,w⟩⟩
    · exact ⟨p,.inr (.inl ⟨u,v⟩)⟩
    · exact ⟨p,.inr (.inr ⟨u,v,w⟩)⟩
  · rintro ⟨p,⟨u,v,w⟩|⟨u,v⟩|⟨u,v,w⟩⟩
    · exact .inl (.inl ⟨u,v,w,p⟩)
    · exact .inl (.inr ⟨u,v,p⟩)
    · exact .inr ⟨u,v,w,p⟩

def Supported (d : Data) := d.a.focus ∈ d.a.scene.participants

def SenseLink (a : Event) :=
  (a.sense = .give ∧ ∃ item ∈ a.scene.objects, Edge.mk a.token item .plannedOwner a.focus ∈ a.facts) ∨
  (a.sense = .please ∧ ∃ x, Principal a.scene x ∧ x ≠ a.focus ∧
    Edge.mk a.token x .delights a.focus ∈ a.facts)

def RootLink (d : Data) :=
  ((d.a.root = .slagh ∨ d.a.root = .hnu ∨ d.a.root = .stha ∨ d.a.root = .sap) ∧
    Linked d.a .intendsToInform) ∨
  (d.a.root = .dharayati ∧ Linked d.a .owesTo) ∨
  (d.a.root = .sprh ∧ Linked d.a .desires) ∨
  ((d.a.root = .radh ∨ d.a.root = .iks) ∧
    ∃ q ∈ d.enquiries, q.event = d.a.token ∧ q.topic = .auspiciousness ∧ q.subject = d.a.focus)

def Prior (d : Data) (k : B015.Initiation) :=
  ∃ c ∈ d.cues, c.reply = d.a.token ∧ c.kind = some k ∧ c.time < d.time ∧
    Principal c.scene d.a.focus

def Answer (d : Data) :=
  ((d.a.root = .shru ∧ d.a.sense = .promise ∧
    (d.a.preverbs.head? = some "prati" ∨ d.a.preverbs.head? = some "ā") ∧ Prior d .request) ∨
   (d.a.root = .grnati ∧ d.a.sense = .encourage ∧
    (d.a.preverbs.head? = some "anu" ∨ d.a.preverbs.head? = some "prati") ∧ Prior d .recitation)) ∧
    ∃ y, Principal d.a.scene y ∧ y ≠ d.a.focus

def Recipient (d : Data) := Supported d ∧ (SenseLink d.a ∨ RootLink d ∨ Answer d)

def senseChoice (d : Data) :=
  let q := d.a.atRole .sampradana
  gift q || pleasing q

def rootChoice (d : Data) :=
  let q := d.a.atRole .sampradana
  audience q || credit q || longing q || fortune (q,d.enquiries)

def answerChoice (d : Data) :=
  let q : Reply := ⟨d.a.atRole .sampradana,d.time,d.cues⟩
  promiseRun q || reciteRun q

-- coverage: 1.4.32 | sense_iff | A transfer must link a supplied object of this event to the planned owner.
-- coverage: 1.4.33 | sense_iff | The source of delight must be a distinct principal.
theorem sense_iff (d : Data) : senseChoice d = true ↔ SenseLink d.a ∧ Supported d := by
  simp only [senseChoice,Bool.or_eq_true,exactGift.iff_spec,exactPleasure.iff_spec,giftSpec,
    pleasingSpec,Receives,Event.atRole,SenseLink,Supported,and_true,or_and_right,and_assoc]

-- coverage: 1.4.34 | root_iff | Link the intended audience to one of the four licensed roots.
-- coverage: 1.4.35 | root_iff | Identify the creditor on a debt edge for the event and the same participant.
-- coverage: 1.4.36 | root_iff | The desire relation gives the endpoint of spṛh in the recipient reading.
-- coverage: 1.4.39 | root_iff | Check the auspiciousness enquiry against the event and its subject.
theorem root_iff (d : Data) : rootChoice d = true ↔ RootLink d ∧ Supported d := by
  simp only [rootChoice,Bool.or_eq_true,exactAudience.iff_spec,exactCreditor.iff_spec,
    exactLonging.iff_spec,exactFortune.iff_spec,audienceSpec,creditSpec,longingSpec,
    fortuneSpec,Receives,By,Event.atRole,RootLink,Linked,Supported,and_true,
    or_and_right,and_assoc,or_assoc]

-- coverage: 1.4.40 | answer_iff | A promise needs a matching earlier request with the focused participant as principal.
-- coverage: 1.4.41 | answer_iff | A recitation reply needs its own earlier cue and the correct nearest preverb.
theorem answer_iff (d : Data) : answerChoice d = true ↔ Answer d ∧ Supported d := by
  simp only [answerChoice,Bool.or_eq_true,exactPromise.iff_spec,exactReciter.iff_spec,
    promiseSpec,reciteSpec,Prompted,Response,Receives,Event.atRole,Answer,Prior,Supported,
    and_true,or_and_right,and_assoc]


def toRecipient (d : Data) := senseChoice d || rootChoice d || answerChoice d

theorem recipient_iff (d : Data) : toRecipient d = true ↔ Recipient d := by
  simp only [toRecipient,Bool.or_eq_true,sense_iff,root_iff,answer_iff,
    Recipient,or_assoc,and_or_left]
  simp only [and_comm]

def SupportedRole (d : Data) (r : Role) :=
  (Source d ∧ r = .source) ∨ (Recipient d ∧ r = .recipient)

def plan : Designator Data where
  event d := d.a.token
  participant d := d.a.focus
  proposes d r := (fromSource d && r == .source) || (toRecipient d && r == .recipient)
  grants := SupportedRole
  correct d r := by simp [SupportedRole,source_iff,recipient_iff]

-- connects: Panini.Certified.Relations | Panini.Whole.Designation | generated | Carry the supported source and recipient designations through the prior-expression test to exactly their complete noun histories.
theorem generated (s : Bool) (x : Input Data) (r : Role) (c : Case) (n : Count) (w : String) :
    (∃ y z h, ((r,y,(c,n),z,h),w) ∈ (derive plan s).run x) ↔
      SupportedRole x.facts r ∧ CaseFor (arg plan x r) c ∧
      Nominal.Numbered x.count n ∧ (x.entry,c,n) ∈ Unknown.identify w :=
  inverse plan s x r c n w

theorem supplied (s : Bool) (x : Input Data) :
    (derive plan s).run x ≠ [] ↔ ready x ∧ (Source x.facts ∨ Recipient x.facts) := by
  rw [total]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r,⟨a,_⟩|⟨a,_⟩⟩
    · exact .inl a
    · exact .inr a
  · rintro (v|v)
    · exact ⟨.source,.inl ⟨v,rfl⟩⟩
    · exact ⟨.recipient,.inr ⟨v,rfl⟩⟩

/-- Independent fields can imply different roles. This diagnostic
locates the overlap without declaring both readings grammatical. -/
theorem overlap (d : Data) :
    (Source d ∧ Recipient d) ↔ Source d ∧ RootLink d := by
  constructor
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    have src : d.a.sense = .study ∨ d.a.sense = .birth ∨ d.a.sense = .manifestation := by
      rcases h.2 with ⟨u,_⟩|⟨u,_⟩|⟨_,u,_⟩
      · exact .inl u
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    rcases b.2 with s|r|a
    · rcases s with ⟨u,_⟩ | ⟨u,_⟩ <;> simp [u] at src
    · exact r
    · rcases a.1 with ⟨_,u,_⟩|⟨_,u,_⟩ <;> simp [u] at src
  · rintro ⟨s,r⟩
    exact ⟨s,s.1,.inr (.inl r)⟩

theorem marked (s : Bool) (x : Input Data) (r : Role)
    (u : SupportedRole x.facts r) (a : ready x) :
    ∃ t w, ((r,context plan x r,t),w) ∈ (derive plan s).run x ∧
      Nouns.replay Arguments.simple s (context plan x r) t w = true := by
  obtain ⟨t,w,h⟩ := every plan s x r a u
  exact ⟨t,w,h,((Designation.full _ _ _ _ _ _ _).mp h).2.2.2⟩

end Panini.Whole.Participants
