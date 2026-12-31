import Panini.Whole.PrefixStack
import Panini.Whole.Pass
import Panini.Certified.Coordination
import Panini.Certified.FirstAccent
import Panini.Certified.PitchExceptions
import Panini.Certified.Sandhi
import Panini.Certified.WordEndings

/-!
# From a prādi compound to the pitch heard after i → y

This is a restricted tatpuruṣa pass. The four first members ni, vi, pari,
prati are considered with initial lexical udātta. The second member is a
disyllable beginning in short a. Stems and keys are SLP1 throughout. The
first members have identical SLP1 and IAST keys. The second key is opaque
to the first-member prescription. The input supplies lexical identity,
semantic links, finite occurrences, substance reference, karmapravacanīya
uses and the concealment sense of ni. No verbal attachment is required.

Sources are Kāśikā and Nyāsa at the following headings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
  The prādi route requires a connected use outside karmapravacanīya.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
  Take the nipāta branch of first-member retention.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.180.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.181.htm
  Use paryanta versus nyanta and vyanta. Nyāsa explicitly permits
  tatpuruṣa and derives the retained pitch by 6.2.2 in this reading.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.192.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.193.htm
  Compare nyakṣa and pratyaṃśu. We give the express ni + anta veto
  priority even over a general non-concealing ni proposal, preserving
  the stated 181 example. This is a local priority convention.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.4.htm
  Retain the removed vowel's actual tone as the source of a possible fall.

The relation describes just these accent grounds on an interpreted pair
with ordinary internal saṃhitā. Other lexical or derivative accent rules,
bahuvrīhi, samāsānta, outer case endings, sentence adjustments and
subsequent tripādī operations lie outside it. The open right-hand class
tests the given analysis, without certifying dictionary attestation.
-/

namespace Panini.Whole.PrefixTone
open Batch Certified
open B132 (Pattern Tone)

structure Input where
  pair : Coordination.Early
  reference : Certified.Particles.Reference := .nonSubstantial
  kp : List Nat := []
  hidden : Bool := false

def Input.left (x : Input) := x.pair.words.x.key
def Input.right (x : Input) := x.pair.words.y.key

def Short (s : String) := s = "ni" ∨ s = "vi"
def Long (s : String) := s = "pari" ∨ s = "prati"
def Prefix (s : String) := Short s ∨ Long s
def Head (s : String) :=
  (∃ rest, s.toList = 'a' :: rest) ∧ (B131.nuclei s).length = 2

def Domain (x : Input) :=
  Prefix x.left ∧ Head x.right ∧
  x.reference = .nonSubstantial ∧ Coordination.Compatible x.pair ∧
  x.pair.words.x.id ∉ x.kp

theorem listed {s : String} (k : Prefix s) :
    s ∈ B015.pradi ∧ s ∈ PitchExceptions.pradi ∧
      s.toList.getLast? = some 'i' ∧ 0 < B143.vowels s := by
  rcases k with ((rfl | rfl) | (rfl | rfl)) <;> decide

/-- The action field is unused by the nipāta designation. No action
link, gati analysis or separate ku route is supplied to the compound. -/
def nipata (x : Input) :=
  Stack.registered ⟨0,.other "",false⟩ {word := x.left, reference := x.reference}

theorem nipata_iff (x : Input) (k : Prefix x.left) :
    nipata x = true ↔ x.reference = .nonSubstantial := by
  rw [nipata, Stack.registered_iff]
  exact and_iff_right (listed k).1

def form (x : Input) (p : Coordination.Plan) :=
  Coordination.particleRun
    ⟨⟨x.pair,[],[],if nipata x then B015.pradi else [],x.kp⟩,p⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa x.pair.words.ids

theorem form_iff (x : Input) (k : Prefix x.left) (p : Coordination.Plan) :
    form x p = true ↔ x.reference = .nonSubstantial ∧
      Coordination.Compatible x.pair ∧ x.pair.words.x.id ∉ x.kp ∧ p = plan x := by
  rw [form,Coordination.exactParticles.iff_spec,← nipata_iff x k]
  have mem : x.pair.words.x.key ∈ B015.pradi := (listed k).1
  cases e : nipata x <;> simp [Coordination.particleSpec,e,mem,plan,and_assoc]

def contact (l r : String) : Sandhi.Window :=
  ⟨Sandhi.basic .i,Sandhi.basic .a,
    l.toList.getLast? == some 'i' && r.toList.head? == some 'a',
    [Sandhi.basic .y,Sandhi.basic .a]⟩

theorem glide_iff (l r : String) (k : Prefix l) :
    Sandhi.beforeVowel Sandhi.yan (contact l r) = true ↔
      ∃ rest, r.toList = 'a' :: rest := by
  rw [Sandhi.exactGlide.iff_spec,Sandhi.BeforeVowel]
  have m : Sandhi.MapsTo (contact l r) Sandhi.yanRows :=
    ⟨.i,[Sandhi.basic .y],rfl,List.mem_cons_self,rfl⟩
  have a : Sandhi.Ac (contact l r).y := .inl List.mem_cons_self
  rw [and_iff_left ⟨a,m⟩]
  simp only [contact,Bool.and_eq_true,beq_iff_eq,(listed k).2.2.1,true_and]
  cases r.toList <;> simp

def lexical (l : String) := B132.acute 0 (B143.vowels l - 1)
def retained (l : String) : Pattern := lexical l ++ [.low,.low]
def promoted (l : String) := B132.acute (B143.vowels l + 1) 0

def translate : Tone → Option B134.Pitch
  | .udatta => .some .udatta
  | .svarita => .some .svarita
  | .low => none

def ordinary (x : Input) : FirstAccent.Query :=
  ⟨{first := x.left, second := x.right, nipata := nipata x},
   (lexical x.left).map translate,B143.vowels x.right,(retained x.left).map translate⟩

theorem retention (x : Input) (h : Domain x) :
    FirstAccent.run FirstAccent.firstClasses .retain (ordinary x) = true := by
  rw [FirstAccent.exactFirstClasses.iff_spec]
  have ref := (nipata_iff x h.1).mpr h.2.2.1
  refine ⟨.inl rfl,?_,⟨.udatta,List.mem_cons_self⟩,?_⟩
  · simp [ordinary,ref]
  · exact ⟨[none,none],⟨h.2.1.2.symm,by simp⟩,List.map_append⟩

/-- A positive plan must have an actual adjacent i,a contact and a
well-formed prior pitch. Both will be used in rendering the result. -/
def enter (x : Input) :=
  ["ni","vi","pari","prati"].contains x.left &&
  Sandhi.beforeVowel Sandhi.yan (contact x.left x.right) &&
  B143.vowels x.right == 2 && form x (plan x) &&
  FirstAccent.run FirstAccent.firstClasses .retain (ordinary x)

theorem enter_iff (x : Input) : enter x = true ↔ Domain x := by
  have known : ["ni","vi","pari","prati"].contains x.left = true ↔ Prefix x.left := by
    simp [Prefix,Short,Long,or_assoc]
  simp only [enter,Bool.and_eq_true,known,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨k,g,v,f,_⟩
    obtain ⟨n,c,b,_⟩ := (form_iff x k _).mp f
    exact ⟨k,⟨(glide_iff _ _ k).mp g,v⟩,n,c,b⟩
  · intro h
    exact ⟨h.1,(glide_iff _ _ h.1).mpr h.2.1.1,h.2.1.2,
      (form_iff x h.1 _).mpr ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2,rfl⟩,retention x h⟩

/-! ## Competing proposals on the uncontracted pair -/

def query (l r : String) (hidden : Bool) (p : Pattern) : PitchExceptions.Ask :=
  ⟨{left := l, right := r, kind := .tat, hidden := hidden, old := lexical l},p⟩

theorem end_ok (l r : String) (b : Bool) (h : Head r) :
    PitchExceptions.EndMember (query l r b (promoted l)) := by
  have v : B143.vowels r = 2 := h.2
  change B143.vowels r ≠ 0 ∧ 0 < B143.vowels l + B143.vowels r ∧
    B143.vowels l + B143.vowels r ≤ B143.vowels l + B143.vowels r + 0 ∧
    promoted l = B132.acute (B143.vowels l + B143.vowels r - 1)
      (B143.vowels l + B143.vowels r + 0 - (B143.vowels l + B143.vowels r))
  simp [v,promoted]

def offer (x : Input) :=
  let q := query x.left x.right x.hidden (promoted x.left)
  PitchExceptions.afterPradi "anta" q || PitchExceptions.openNi q ||
    PitchExceptions.against q

def veto (x : Input) :=
  PitchExceptions.blockedLimit (query x.left x.right x.hidden (retained x.left))

def Ground (x : Input) :=
  x.right = "anta" ∨ (x.left = "ni" ∧ x.hidden = false) ∨
  (x.left = "prati" ∧ PitchExceptions.Amsu x.right)

def Block (x : Input) := Short x.left ∧ x.right = "anta"
def Final (x : Input) := Ground x ∧ ¬ Block x

theorem offer_iff (x : Input) (h : Domain x) : offer x = true ↔ Ground x := by
  let q := query x.left x.right x.hidden (promoted x.left)
  have e : PitchExceptions.EndMember q := end_ok _ _ _ h.2.1
  have j : PitchExceptions.Joined q.f := by change PitchExceptions.Kind.tat ≠ .free; decide
  have m : PitchExceptions.WithPreverb q.f := ⟨j,(listed h.1).2.1⟩
  have t : q.f.kind = .tat := rfl
  change (PitchExceptions.afterPradi "anta" q || PitchExceptions.openNi q ||
    PitchExceptions.against q) = true ↔ _
  simp only [Bool.or_eq_true,PitchExceptions.exactLimit.iff_spec,
    PitchExceptions.exactNi.iff_spec,PitchExceptions.exactAgainst.iff_spec,
    PitchExceptions.Limit,PitchExceptions.OpenNi,PitchExceptions.Against,
    PitchExceptions.At,e,j,m,t,true_and,and_true,or_assoc]
  rfl

theorem veto_iff (x : Input) (h : Domain x) : veto x = true ↔ Block x := by
  rw [veto,PitchExceptions.exactLimitBlock.iff_spec]
  constructor
  · exact fun b => ⟨b.2.1,b.2.2.1⟩
  · rintro ⟨s,r⟩
    refine ⟨by change PitchExceptions.Kind.tat ≠ .free; decide,s,r,?_⟩
    have w : B143.vowels x.left = 1 := by rcases s with e|e <;> rw [e] <;> rfl
    have v : B143.vowels x.right = 2 := h.2.1.2
    change 0 < B143.vowels x.left ∧ B143.vowels x.left ≤
      B143.vowels x.left + B143.vowels x.right + 0 ∧
      retained x.left = B132.acute (B143.vowels x.left - 1)
        (B143.vowels x.left + B143.vowels x.right + 0 - B143.vowels x.left)
    unfold retained lexical
    rw [w,v]
    decide

def wins (x : Input) := offer x && !veto x

theorem priority (x : Input) (h : Domain x) : wins x = true ↔ Final x := by
  simp only [wins, Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    offer_iff x h,veto_iff x h,Final]

def chosen (x : Input) :=
  if wins x then promoted x.left else retained x.left

/-- A successful prohibition witnesses a real conflict with a positive
proposal, and restores the very contour licensed by first-member retention. -/
theorem suppression (x : Input) (h : Domain x) (b : Block x) :
    offer x = true ∧ chosen x = retained x.left ∧ chosen x ≠ promoted x.left := by
  have n : wins x ≠ true := fun a => ((priority x h).mp a).2 b
  rw [chosen,if_neg n]
  refine ⟨(offer_iff x h).mpr (.inl b.2),rfl,?_⟩
  rcases b.1 with e|e <;> rw [e] <;> decide

/-! ## Carry the pre-glide accent to the heard vowel tier -/

def asTone : Tone → WordEndings.Tone
  | .low => .low
  | .udatta => .high
  | .svarita => .svarita

def atSlot (p : Pattern) (i : Nat) := p[i]?.getD .low

def afterY (n : Nat) (p : Pattern) : WordEndings.AfterGlide :=
  ⟨.y,some (asTone (atSlot p (n-1))),⟨.a,asTone (atSlot p n),false⟩,
    ⟨.a,.svarita,false⟩⟩

def change (n : Nat) (p : Pattern) := WordEndings.glideAccent (afterY n p)

theorem change_iff (n : Nat) (p : Pattern) :
    change n p = true ↔
      (atSlot p (n-1) = .udatta ∨ atSlot p (n-1) = .svarita) ∧ atSlot p n = .low := by
  rw [change,WordEndings.exactGlideAccent.iff_spec]
  simp [WordEndings.GlideAccentSpec,afterY]
  cases atSlot p (n-1) <;> cases atSlot p n <;> simp [asTone]

def hear (n : Nat) (p : Pattern) :=
  p.take (n-1) ++ [if change n p then Tone.svarita else atSlot p n] ++ p.drop (n+1)

theorem hear_final (l : String) (k : Prefix l) :
    hear (B143.vowels l) (promoted l) = B132.acute (B143.vowels l) 0 := by
  have n : change (B143.vowels l) (promoted l) ≠ true := by
    rw [Ne,change_iff]
    rcases k with ((rfl | rfl) | (rfl | rfl)) <;> decide
  rw [hear,if_neg n]
  rcases k with ((rfl | rfl) | (rfl | rfl)) <;> rfl

theorem hear_short (l : String) (k : Short l) :
    hear (B143.vowels l) (retained l) = [.svarita,.low] := by
  have y : change (B143.vowels l) (retained l) = true := by
    rw [change_iff]
    rcases k with rfl|rfl <;> decide
  rw [hear,if_pos y]
  rcases k with rfl|rfl <;> rfl

theorem hear_long (l : String) (k : Long l) :
    hear (B143.vowels l) (retained l) = [.udatta,.low,.low] := by
  have n : change (B143.vowels l) (retained l) ≠ true := by
    rw [Ne,change_iff]
    rcases k with rfl|rfl <;> decide
  rw [hear,if_neg n]
  rcases k with rfl|rfl <;> rfl

def spell (l r : String) :=
  String.mk (l.toList.dropLast ++ ['y'] ++ r.toList)

def Written (l r s : String) :=
  ∃ pre : List Char, l.toList = pre ++ ['i'] ∧ s.toList = pre ++ ['y'] ++ r.toList

theorem spelling (l r s : String) (k : Prefix l) :
    Written l r s ↔ s = spell l r := by
  have a : l.toList = l.toList.dropLast ++ ['i'] := by
    rcases k with ((rfl | rfl) | (rfl | rfl)) <;> rfl
  constructor
  · rintro ⟨pre,h,w⟩
    have t := List.append_cancel_right (h.symm.trans a)
    subst pre
    exact String.ext w
  · rintro rfl
    exact ⟨_,a,rfl⟩

def Audible (x : Input) (p : Pattern) :=
  (Final x ∧ p = B132.acute (B143.vowels x.left) 0) ∨
    (¬Final x ∧ ((Short x.left ∧ p = [.svarita,.low]) ∨
      (Long x.left ∧ p = [.udatta,.low,.low])))

theorem hearing (x : Input) (h : Domain x) (p : Pattern) :
    Audible x p ↔ p = hear (B143.vowels x.left) (chosen x) := by
  by_cases e : Final x
  · simp [Audible,e,chosen,(priority x h).mpr e,hear_final x.left h.1]
  · have n := mt (priority x h).mp e
    rw [chosen,if_neg n]
    rcases h.1 with s|l
    · have a : ¬ Long x.left := by rcases s with t|t <;> simp [Long,t]
      simp [Audible,e,s,a,hear_short _ s]
    · have a : ¬ Short x.left := by rcases l with t|t <;> simp [Short,t]
      simp [Audible,e,l,a,hear_long _ l]

/-! ## Exact traces and projected outputs -/

abbrev Trace := Coordination.Plan × Pattern
abbrev Result := String × Pattern

def Evidence (x : Input) (o : Result) :=
  Domain x ∧ Written x.left x.right o.1 ∧ Audible x o.2

def History (x : Input) (t : Trace) (o : Result) :=
  Evidence x o ∧ t.1 = .join .tatpurusa [x.pair.words.x.id,x.pair.words.y.id] ∧
  ((Final x ∧ t.2 = B132.acute (B143.vowels x.left + 1) 0) ∨
   (¬Final x ∧ t.2 = B132.acute 0 (B143.vowels x.left + 1)))

def render (x : Input) (p : Pattern) : Result :=
  (spell x.left x.right,hear (B143.vowels x.left) p)

def run (x : Input) : List (Trace × Result) :=
  if enter x then
    let p := chosen x
    [((plan x,p),render x p)]
  else []

theorem projection (x : Input) (h : Domain x) (o : Result) :
    Evidence x o ↔ o = render x (chosen x) := by
  rw [Evidence,and_iff_right h,spelling _ _ _ h.1,hearing x h]
  exact (Prod.ext_iff (x := o) (y := render x (chosen x))).symm

theorem trace_iff (x : Input) (h : Domain x) (t : Trace) (o : Result) :
    History x t o ↔ t = (plan x,chosen x) ∧ o = render x (chosen x) := by
  have a : retained x.left = B132.acute 0 (B143.vowels x.left + 1) := by
    rcases h.1 with ((e|e)|(e|e)) <;> rw [e] <;> rfl
  rw [History,projection x h,Prod.ext_iff (x := t)]
  by_cases k : Final x
  · simp [k,chosen,(priority x h).mpr k,plan,Coordination.Pair.ids,promoted,and_comm]
  · simp [k,chosen,mt (priority x h).mp k,plan,Coordination.Pair.ids,a,and_comm]

-- connects: Panini.Certified.Coordination | Panini.Certified.PitchExceptions | complete | Carry the obligatory prādi tatpuruṣa and its two actual member keys to the competing anta, ni and prati accent decisions.
-- connects: Panini.Certified.FirstAccent | Panini.Certified.WordEndings | complete | Recover the retained first-member tone at a blocked boundary and transmit a fall just when the removed i was the acute vowel.
-- connects: Panini.Certified.Sandhi | Panini.Certified.PitchExceptions | complete | Interpret the winning pre-contact contour on the same i plus a pair and certify the joined spelling with one fewer nucleus.
theorem complete (x : Input) (t : Trace) (o : Result) :
    (t,o) ∈ run x ↔ History x t o := by
  by_cases h : Domain x
  · rw [trace_iff x h]
    simp [run,(enter_iff x).mpr h]
  · simp [run,mt (enter_iff x).mp h,History,Evidence,h]

theorem progress (x : Input) : Domain x ↔ ∃ t o, History x t o := by
  constructor
  · intro h
    exact ⟨_,_,(complete x _ _).mp (by rw [run,if_pos ((enter_iff x).mpr h)]; exact List.mem_cons_self)⟩
  · rintro ⟨_,_,p⟩
    exact p.1.1

def pass : Pass Input Trace Result :=
  ⟨Domain,History,run,complete,progress⟩

theorem sound_complete (x : Input) (o : Result) :
    o ∈ pass.outputs x ↔ Evidence x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨_,p⟩
    exact p.1
  · intro h
    exact ⟨(plan x,chosen x),(trace_iff x h.1 _ o).mpr ⟨rfl,(projection x h.1 o).mp h⟩⟩

/-- Total, nonrecursive scheduling. There is one structural and lexical
test, one contest, then one internal contact. Every scan is on finite data. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

theorem witness (x : Input) (h : Domain x) :
    pass.outputs x = [render x (chosen x)] := by
  change (run x).map Prod.snd = _
  rw [run,if_pos ((enter_iff x).mpr h)]
  rfl

/-- Any result loses one slot. The remaining tier contains a falling
vowel exactly on the retained monosyllabic branch. -/
theorem footprint {x : Input} {o : Result} (p : o ∈ pass.outputs x) :
    o.2.length + 1 = B143.vowels x.left + B143.vowels x.right ∧
    (Tone.svarita ∈ o.2 ↔ Short x.left ∧ ¬ Final x) := by
  obtain ⟨d,_,a⟩ := (sound_complete x o).mp p
  have v : B143.vowels x.right = 2 := d.2.1.2
  rw [v]
  rcases a with ⟨f,t⟩ | ⟨n,(⟨s,t⟩|⟨l,t⟩)⟩
  · simp [t,f,B132.acute,B132.lows,List.mem_replicate]
  · have w : B143.vowels x.left = 1 := by rcases s with e|e <;> rw [e] <;> rfl
    simp [w,t,n,s]
  · have w : B143.vowels x.left = 2 := by rcases l with e|e <;> rw [e] <;> rfl
    have z : ¬ Short x.left := by rcases l with e|e <;> simp [Short,e]
    simp [w,t,z]

def sample (l r : String) : Input :=
  {pair := ⟨⟨⟨7,l,none⟩,⟨9,r,none⟩,[(9,7)]⟩,[]⟩}

example : pass.outputs (sample "pari" "anta") = [("paryanta",[.low,.low,.udatta])] := by decide
example : pass.outputs (sample "ni" "anta") = [("nyanta",[.svarita,.low])] := by decide
example : pass.outputs (sample "vi" "anta") = [("vyanta",[.svarita,.low])] := by decide
example : ("nyanta",[Tone.low,.udatta]) ∉ pass.outputs (sample "ni" "anta") := by decide
example : pass.outputs (sample "ni" "akza") = [("nyakza",[.low,.udatta])] := by decide
example : pass.outputs (sample "prati" "aMSu") = [("pratyaMSu",[.low,.low,.udatta])] := by decide

-- Synthetic changes of sense, lexical key and structural evidence.
example : pass.outputs {sample "ni" "akza" with hidden := true} =
    [("nyakza",[.svarita,.low])] := by decide
example : pass.outputs {sample "prati" "aMSu" with kp := [7]} = [] := by decide
example : pass.outputs (sample "pari" "antar") = [("paryantar",[.udatta,.low,.low])] := by decide
example : pass.outputs (sample "pari" "vana") = [] := by decide
example : pass.outputs {sample "pari" "anta" with reference := .substance} = [] := by decide
example : pass.outputs {pair := ⟨⟨⟨7,"ni",none⟩,⟨9,"anta",none⟩,[]⟩,[]⟩} = [] := by decide

end Panini.Whole.PrefixTone
