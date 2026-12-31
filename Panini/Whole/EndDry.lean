import Panini.Whole.LostStop
import Panini.Whole.Nominal
import Panini.Certified.Absolutives
import Panini.Certified.Consonants
import Panini.Grammar.Phonemes

/-!
# Two effects of replacing the initial t of kta after śuṣ

The Kāśikā under 8.2.51 has śuṣkaḥ and śuṣkavān. The Nyāsa explicitly
raises ṣṭutva and explains why the k is a late replacement, even for
śuṣka. We derive the first example. The masculine and neuter oblique
cells below are predictions. The control is unprefixed tuṣ in the
completed sense 'became pleased'. The Kāśikā also quotes tuṣṭa in a
*present* use under 3.2.188. That separate grant is outside this test.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm

Scope is the agent of an intransitive past event, kta only. Check the
original citation with the LostStop log, including the marker no longer
heard. Assume root preparation and test for direct contact. We neither
decide iṭ nor accept intervening material. This differs from SuffixIt
and NisthaBlock, and neither of LostStop's d-contact edits is reused.
The ordinary short-a gender, nonvocative case and cardinal are supplied.
No present reading, compound, preverb, feminine, accent, external sandhi,
or independent licensing of agreement or case.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.72.htm

Resolve the nominal tail on the still dental stem. Then 8.2.51 sees
the retained kta history. Only the ensuing k is transparent to ṣ in
the scan of a nonfinal n (compare arkeṇa under 8.4.2). Finally 8.4.41
can change only the t still present at that contact. In particular the
dental in tuṣt- already blocked the nasal change before becoming ṭ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

namespace Panini.Whole.EndDry
open Batch Certified Derivation Integration
open B063 (Count Case)

inductive Root where
  | dry | pleased
  deriving DecidableEq

def lead : Root → Char
  | .dry => 'ś'
  | .pleased => 't'

def root (r : Root) := String.mk [lead r, 'u', 'ṣ']

structure Input where
  entry : Root
  time : Tense.Calendar
  taught : List B008.Phone
  valency : Absolutives.Valency := .intransitive
  gap : List Char := []
  gender : Grammar.Paradigm.Gender := .masc
  cas : Case := .nom
  count : Nat := 1

def Eligible (x : Input) :=
  Tense.Past x.time ∧ x.valency = .intransitive ∧
  x.taught = LostStop.taught .kta ∧ x.gap = []

def allowed (x : Input) :=
  Tense.nistha {time := x.time, result := .give .kta} &&
  Absolutives.ktaAgent {affix := .kta, result := .agent, valency := x.valency} &&
  decide (LostStop.scan x.taught = LostStop.expected .kta) && x.gap.isEmpty

def body (x : Input) := (Markers.spell (Markers.audible (LostStop.scan x.taught))).toList

-- connects: Panini.Whole.LostStop | Panini.Certified.Absolutives | eligible_iff | A recognized kta needs the agent reading of this ordinary past event before its surviving dental is used.
theorem eligible_iff (x : Input) : allowed x = true ↔ Eligible x := by
  simp [allowed,Eligible,Tense.exactNistha.iff_spec,Tense.NisthaLaw,
    Absolutives.exactKtaAgent.iff_spec,Absolutives.KtaAgentSpec,Absolutives.Extended,
    LostStop.scan_iff,and_assoc]

theorem exposure (x : Input) (h : Eligible x) :
    LostStop.Cuts x.taught .kta ∧ body x = ['t','a'] := by
  have c := (LostStop.scan_iff x.taught .kta).mpr h.2.2.1
  refine ⟨LostStop.cuts _ _ c,?_⟩
  rw [body,c]
  rfl

/-! Attachment and resolution are deliberately separated from finishing.
The lexical test uses the segment in the resolved stem, together with
the suffix history. The final a can already have fused with a case vowel. -/

def early := Nominal.attachment.chain (Nominal.resolution false) (Nominal.attach_safe false)

def request (x : Input) (s : List Char) : Nominal.Request :=
  ⟨root x.entry ++ String.mk s,x.gender,x.cas,x.count⟩

def dental (r : Root) := (root r).push 't'
def afterK (r : Root) := (root r).push (if r = .dry then 'k' else 't')
def printed (r : Root) := (root r).push (if r = .dry then 'k' else 'ṭ')
def tail (x : Input) (n : Count) := Nominal.underlying x.gender x.cas n

theorem resolved (x : Input) (h : Eligible x) :
    early.outputs (request x (body x)) = (NumberCase.number? x.count).toList.map
      (fun n => (⟨dental x.entry,tail x n⟩ : Nominal.Tail)) := by
  have b : Retroflex.base? (request x (body x)).stem = some (dental x.entry) := by
    rw [(exposure x h).2]
    cases e : x.entry <;> simp only [request,e] <;> rfl
  rw [early,Pass.outputs_chain]
  change ((Nominal.produce _).toList.map Prod.snd).flatMap _ = _
  rw [Nominal.selected,b]
  change ((Option.bind (some (dental x.entry)) (fun a =>
    (NumberCase.number? x.count).map (fun n =>
      (Nominal.cellIndex x.cas n, Nominal.attachAt (request x (body x)) a n)))).toList.map
      Prod.snd).flatMap _ = _
  cases c : NumberCase.number? x.count with
  | none => rfl
  | some n =>
    change (Nominal.resolution false).outputs
      (Nominal.attachAt (request x (body x)) (dental x.entry) n) ++ [] = _
    rw [List.append_nil,Nominal.resolve_outputs _ _ rfl]
    rfl

def slp : Char → Char
  | 'ś' => 'S' | 'ṣ' => 'z' | c => c

def site (x : Input) (s : List Char) (b : String) : FinalConsonants.Frame :=
  {key := String.mk ((root x.entry).data.map slp),
   lead := (b.data.take 2).map slp, last := slp (b.data[2]?.getD '?'),
   ending := LostStop.ending s, intervening := x.gap}

def replaceK (x : Input) (s : List Char) (b : String) :=
  let q := site x s b
  let candidate := (b.data.dropLast.map slp) ++ 'k' :: s.tail
  FinalConsonants.test (FinalConsonants.operations .shush) ⟨q,candidate⟩

def changeHead (x : Input) (s : List Char) (t : Nominal.Tail) : Nominal.Tail :=
  if replaceK x s t.base then {t with base := (String.mk t.base.data.dropLast).push 'k'}
  else t

-- connects: Panini.Whole.LostStop | Panini.Certified.FinalConsonants | lexical_iff | The original teaching supplies the kta recognized across inflection, and only the śuṣ boundary licenses a new k.
theorem lexical_iff (x : Input) (h : Eligible x) :
    replaceK x (body x) (dental x.entry) = true ↔ x.entry = .dry := by
  simp only [replaceK,(exposure x h).2,FinalConsonants.exactShush.iff_spec,
    site,h.2.2.2]
  cases x.entry
  · exact iff_of_true ⟨rfl,'k',⟨rfl,rfl⟩,.inl ⟨rfl,.inr ⟨.inl (by decide),rfl⟩⟩⟩ rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨_,_,⟨hh,_⟩,_⟩
    exact (by decide : "tuz" ≠ "Suz") hh

theorem edit (x : Input) (h : Eligible x) (f : String) :
    changeHead x (body x) ⟨dental x.entry,f⟩ = ⟨afterK x.entry,f⟩ := by
  simp only [changeHead,lexical_iff x h]
  cases x.entry <;> rfl

structure Trace where
  residue : List Char
  beforeK : Nominal.Tail
  deriving DecidableEq

def prepare (x : Input) : List (Trace × Nominal.Tail) :=
  if allowed x then
    let s := body x
    (early.outputs (request x s)).map (fun t => (⟨s,t⟩,changeHead x s t))
  else []

def record (x : Input) (n : Count) : Trace × Nominal.Tail :=
  (⟨['t','a'],⟨dental x.entry,tail x n⟩⟩,⟨afterK x.entry,tail x n⟩)

def Domain (x : Input) := Eligible x ∧ ∃ n, Nominal.Numbered x.count n

def Issued (x : Input) (z : Trace) (t : Nominal.Tail) :=
  Eligible x ∧ ∃ n, Nominal.Numbered x.count n ∧ record x n = (z,t)

theorem prepared (x : Input) (h : Eligible x) :
    prepare x = (NumberCase.number? x.count).toList.map (record x) := by
  simp only [prepare,(eligible_iff x).mpr h,if_true,resolved x h,List.map_map,
    Function.comp_def,edit x h]
  rw [(exposure x h).2]
  rfl

-- connects: Panini.Whole.Resolution | Panini.Certified.FinalConsonants | issued_iff | Resolve each case before changing the suffix head, preserving the actual case tail and the pre-change form.
theorem issued_iff (x : Input) (z : Trace) (t : Nominal.Tail) :
    (z,t) ∈ prepare x ↔ Issued x z t := by
  by_cases h : Eligible x
  · simp [prepared x h,Issued,h,Option.mem_def,Nominal.column]
  · simp [prepare,eligible_iff,Issued,h]

def first : Pass Input Trace Nominal.Tail where
  accepts := Domain
  allows := Issued
  run := prepare
  checked := issued_iff
  progress x := by
    constructor
    · rintro ⟨h,n,p⟩
      exact ⟨_,_,h,n,p,rfl⟩
    · rintro ⟨_,_,h,n,p,_⟩
      exact ⟨h,n,p⟩

theorem feeds : first.Feeds Nominal.surface := fun _ _ _ _ => trivial

def junction := first.chain Nominal.surface feeds

/-- The projected ṇatva test is on the actual base *before* ṣṭutva. -/
theorem live (r : Root) : Retroflex.Live (afterK r) ↔ r = .dry := by
  rw [← Retroflex.live_iff]
  cases r <;> decide

-- connects: Panini.Certified.FinalConsonants | Panini.Whole.Surface | scan_iff | The new k makes the same ṣ visible to the internal nasal, while retained t stops the scan.
theorem scan_iff {x z t} (h : (z,t) ∈ prepare x) :
    Nominal.scan t.base = true ↔ x.entry = .dry := by
  obtain ⟨_,n,_,e⟩ := (issued_iff x z t).mp h
  have he : (record x n).2 = t := congrArg Prod.snd e
  subst t
  rw [Nominal.scan_iff]
  exact live x.entry

def retro (neighbor target : Char) :=
  Consonants.runRetro
    {neighbor := (Grammar.Phonemes.readSound? (slp neighbor)).getD .a,
     target := (Grammar.Phonemes.readSound? (slp target)).getD .a,
     afterNeighbor := true, joint := .internal, expanded := false, result := .«ṭ»}

/-- Only the fourth segment is examined. All supported segments up to
this position have one IAST character apiece. -/
def late (w : String) : String :=
  match w.data with
  | a :: b :: c :: d :: rest =>
    if retro c d then String.mk (a :: b :: c :: 'ṭ' :: rest) else w
  | _ => w

theorem priority (d : Char) (h : d = 'k' ∨ d = 't') :
    retro 'ṣ' d = true ↔ d = 't' := by
  rw [retro,Consonants.exactRetroflex.iff_spec]
  rcases h with rfl | rfl
  · change Consonants.retroSpec ⟨.k,.«ṣ»,true,.internal,false,.«ṭ»⟩ ↔ _
    simp [Consonants.retroSpec,Consonants.veto42,Consonants.veto43,Consonants.matchesRow,List.zip]
  · change Consonants.retroSpec ⟨.t,.«ṣ»,true,.internal,false,.«ṭ»⟩ ↔ _
    simp [Consonants.retroSpec,Consonants.veto42,Consonants.veto43,Consonants.matchesRow,List.zip]

theorem final_contact (r : Root) (f : String) :
    late (afterK r ++ f) = printed r ++ f := by
  cases r
  · change (if retro 'ṣ' 'k' then String.mk (['ś','u','ṣ','ṭ'] ++ f.data)
      else "śuṣk" ++ f) = "śuṣk" ++ f
    rw [if_neg (fun h => (by decide : ('k' : Char) ≠ 't') ((priority 'k' (.inl rfl)).mp h))]
  · change (if retro 'ṣ' 't' then String.mk (['t','u','ṣ','ṭ'] ++ f.data)
      else "tuṣt" ++ f) = "tuṣṭ" ++ f
    rw [if_pos ((priority 't' (.inr rfl)).mpr rfl)]
    rfl

def words (x : Input) := (junction.outputs x).map late

/-- Specify the case and its allowed pause ending independently of the
program. Only the dry reading has the transparent gap. No test, scan,
or generated list occurs here. -/
def Reading (x : Input) (w : String) :=
  Eligible x ∧ ∃ n f, Nominal.Numbered x.count n ∧ Nominal.AtPause (tail x n) f ∧
    w = printed x.entry ++ Nominal.writes (decide (x.entry = .dry)) f

-- connects: Panini.Whole.Surface | Panini.Certified.Consonants | sound_complete | Reuse the actual nominal pause and nasal result in the word before inspecting the remaining ṣ plus dental contact.
theorem sound_complete (x : Input) (w : String) : w ∈ words x ↔ Reading x w := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨z,t,f,b⟩,hp,hf⟩ := (junction.realizes x v).mp hv
    change Issued x z t at hp
    change Nominal.Finished t (f,b) v at hf
    obtain ⟨d,n,hn,e⟩ := hp
    have he : (record x n).2 = t := congrArg Prod.snd e
    subst t
    obtain ⟨pause,scan,out⟩ := hf
    have eq : b = decide (x.entry = .dry) :=
      Bool.eq_iff_iff.mpr (scan.trans ((live x.entry).trans decide_eq_true_iff.symm))
    refine ⟨d,n,f,hn,pause,?_⟩
    subst b v
    exact final_contact _ _
  · rintro ⟨d,n,f,hn,hf,rfl⟩
    let b := decide (x.entry = .dry)
    let a := Nominal.writes b f
    refine List.mem_map.mpr ⟨afterK x.entry ++ a,?_,final_contact _ _⟩
    refine (junction.realizes _ _).mpr ⟨((record x n).1,(record x n).2,f,b),
      ⟨d,n,hn,rfl⟩,hf,?_,rfl⟩
    exact decide_eq_true_iff.trans (live x.entry).symm

theorem continues {x z t} (h : (z,t) ∈ prepare x) :
    ∃ p w, ((z,t,p),w) ∈ junction.run x ∧ late w ∈ words x := by
  obtain ⟨p,w,g⟩ := first.continues Nominal.surface feeds h
  exact ⟨p,w,g,List.mem_map.mpr ⟨w,List.mem_map.mpr ⟨_,g,rfl⟩,rfl⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, Reading x w := by
  constructor
  · rintro ⟨d,n,p⟩
    obtain ⟨f,h⟩ := Nominal.edges_total (tail x n)
    exact ⟨_,d,n,f,p,h,rfl⟩
  · rintro ⟨_,d,n,_,p,_⟩
    exact ⟨d,n,p⟩

/-- Only structural scans of finite strings, citations and times.
One case, one lexical trial, and one final target on each pause path. -/
theorem bound (x : Input) : (words x).length ≤ 2 := by
  rw [words,List.length_map,junction,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap _).length ≤ 2
  by_cases h : Eligible x
  · rw [prepared x h]
    cases NumberCase.number? x.count with
    | none => exact Nat.zero_le _
    | some n =>
      change ((Nominal.surface.outputs (record x n).2) ++ []).length ≤ 2
      rw [List.append_nil]
      change ((Nominal.spellings _).map Prod.snd).length ≤ 2
      rw [List.length_map,Nominal.spellings,List.length_map]
      unfold Nominal.edges
      split
      · cases Conflict.Transfer.Trace.finish _ <;> simp
      · rw [List.length_map]
        decide
      · simp
  · simp [prepare,eligible_iff,h]

def sample (r : Root) (c : Case) : Input :=
  {entry := r, time := LostStop.past, taught := LostStop.taught .kta, cas := c}

theorem witness :
    prepare (sample .dry .instr) = [(⟨['t','a'],⟨"śuṣt","ena"⟩⟩,⟨"śuṣk","ena"⟩)] ∧
    words (sample .dry .nom) = ["śuṣkaḥ"] ∧
    words (sample .dry .instr) = ["śuṣkeṇa"] ∧
    words (sample .pleased .instr) = ["tuṣṭena"] ∧
    words {sample .dry .gen with count := 4} = ["śuṣkāṇām"] ∧
    words {sample .dry .nom with count := 3, gender := .neuter} = ["śuṣkāṇi"] ∧
    words {sample .dry .acc with count := 3} = ["śuṣkān"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Without the lexical edit, the same resolved input would feed both
the wrong nasal scan and a spurious ṣṭ contact. -/
theorem contrast :
    (Nominal.surface.outputs ⟨"śuṣt","ena"⟩).map late = ["śuṣṭena"] ∧
    "śuṣṭena" ∉ words (sample .dry .instr) ∧
    "śuṣkena" ∉ words (sample .dry .instr) ∧
    "tuṣṭeṇa" ∉ words (sample .pleased .instr) := by
  rw [witness.2.2.1,witness.2.2.2.1]
  exact ⟨rfl,by decide,by decide,by decide⟩

theorem controls :
    words {sample .dry .nom with gap := ['i']} = [] ∧
    words {sample .dry .nom with taught := [LostStop.t,B008.oral .a]} = [] ∧
    words {sample .dry .nom with taught := LostStop.taught .ktavatu} = [] ∧
    words {sample .dry .nom with valency := .objectIntended} = [] ∧
    words {sample .dry .nom with count := 0} = [] ∧
    words {sample .dry .nom with time.more := [⟨7,some 1⟩]} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.EndDry
