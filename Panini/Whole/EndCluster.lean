import Panini.Whole.LostStop
import Panini.Whole.LostCause
import Panini.Whole.AgentKrt
import Panini.Whole.Nominal

/-!
# When the same cluster condition is obligatory, optional or overruled

Ordinary unprefixed past kta of drā (kutsāyāṃ gatau), traiṅ (pālane),
dhyai (cintāyām) and yā (prāpaṇe). These are dictionary entries after
root marker removal. We take the role and agreement analysis as given,
with direct contact after independent iṭ decisions. A supplied gap
rejects this route. The caller supplies an original affix citation with
unspecified accent, the event calendar and cardinality of the masculine
nominative referent. No ktavatu, inflection outside this row, homonyms,
preverbs, accent, or external sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
  Kāśikā on the prospective niṣṭhā designation in the past.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
  Kāśikā on lexical ec and the initial ś marker exception.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.43.htm
  Laghu and Bālamanoramā on drāṇaḥ. Kāśikā gives yātaḥ against taking
  a single glide for a cluster.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.56.htm
  Kāśikā gives trāṇaḥ and trātaḥ. Nyāsa identifies traiṅ and the
  otherwise obligatory change under 43.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.57.htm
  Kāśikā gives dhyātaḥ. Bālamanoramā explains the prior ā substitution
  and the ensuing bar even though the cluster condition is satisfied.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
  Kāśikā on within-word ṇatva across vowels. Here the trigger r is
  in the root, the only intervener ā. Dual and plural are predictions.

LostStop's d contacts and FinalR's final ṝ are outside this family.
We reuse the suffix analysis of LostStop. The lexical ā used here is
tested against the actual k marker, then fed to 43 before 56 and 57.
Only the resulting joint goes to retroflexion. Nominal realization is
a projection of that stem to the independent short-a paradigm. In these
three nominatives the changed internal consonant does not affect the
case ending. The composition makes no claim of reversing 8.2.1.
-/

namespace Panini.Whole.EndCluster
open Batch Certified Derivation Integration
open LostCause (Dental)
open AgentKrt (Initial)
abbrev Text := List Char

inductive Root where
  | dra | trai | dhyai | ya
  deriving DecidableEq

def Root.onset : Root → List Initial
  | .dra => [⟨.d,"d",'d'⟩,⟨.r,"r",'r'⟩]
  | .trai => [⟨.t,"t",'t'⟩,⟨.r,"r",'r'⟩]
  | .dhyai => [⟨.dh,"dh",'D'⟩,⟨.y,"y",'y'⟩]
  | .ya => [⟨.y,"y",'y'⟩]

def Root.front (r : Root) := r.onset.map Initial.slp
def Root.original : Root → B123.V
  | .trai | .dhyai => .ai
  | _ => .aa

structure Input where
  root : Root
  time : Tense.Calendar
  citation : List B008.Phone
  count : Nat := 1
  gap : Text := []

def Domain (x : Input) :=
  Tense.Past x.time ∧ x.citation = LostStop.taught .kta ∧ x.gap = [] ∧ 0 < x.count

def gate (x : Input) :=
  Tense.nistha {time := x.time,result := .give .kta} &&
    decide (LostStop.scan x.citation = LostStop.expected .kta) &&
    x.gap.isEmpty && decide (0 < x.count)

-- connects: Panini.Certified.Tense | Panini.Whole.LostStop | gate_iff | The kta licensed by the event must also be recognized in the original marker log.
theorem gate_iff (x : Input) : gate x = true ↔ Domain x := by
  simp [gate,Tense.exactNistha.iff_spec,Tense.NisthaLaw,LostStop.scan_iff,Domain,and_assoc]

def heard (x : Input) :=
  (Markers.spell (Markers.audible (LostStop.scan x.citation))).toList

def initial (x : Input) : Option B123.C :=
  if (Markers.deleted (LostStop.scan x.citation)).head? = some LostStop.k
  then some .k else none

theorem residue (x : Input) (h : Domain x) :
    LostStop.Cuts x.citation .kta ∧ heard x = ['t','a'] ∧ initial x = some .k := by
  have s := (LostStop.scan_iff _ .kta).mpr h.2.1
  refine ⟨LostStop.cuts _ _ s,?_⟩
  rw [heard,initial,s]
  exact ⟨rfl,rfl⟩

def vowelSite (r : Root) (m : Option B123.C) : LexicalChanges.FinalSite :=
  let cs := r.onset.map fun c => B123.Phone.con c.sound
  ⟨.upadesaRoot,cs,.vow r.original,some ⟨.other,m,[]⟩,cs ++ [.vow .aa]⟩

def vowel (r : Root) (m : Option B123.C) : Char :=
  if LexicalChanges.lexA (vowelSite r m) then 'A'
  else if r.original = .ai then 'E' else 'A'

theorem edit_iff (r : Root) (m : Option B123.C) :
    LexicalChanges.lexA (vowelSite r m) = true ↔
      (r = .trai ∨ r = .dhyai) ∧ m ≠ some .sh := by
  rw [LexicalChanges.exactFinalA.iff_spec]
  cases r <;> simp [LexicalChanges.FinalA,LexicalChanges.Ec,vowelSite,Root.original]

-- connects: Panini.Whole.LostStop | Panini.Certified.LexicalChanges | prepared | The same deletion log exposes ta and allows lexical ai to become ā before this k-marked affix.
theorem prepared (x : Input) (h : Domain x) :
    vowel x.root (initial x) = 'A' ∧ heard x = ['t','a'] := by
  obtain ⟨_,s,k⟩ := residue x h
  refine ⟨?_,s⟩
  rw [k]
  cases x.root <;> simp [vowel,edit_iff,Root.original]

/- The keys trA and DyA of FinalConsonants are the normalized lexical
entries. For this closed lexicon each is recovered uniquely from the
prepared root. A pre-normalization ai never licenses the cluster change. -/

def site (r : Root) (v : Char) (s : Text) : FinalConsonants.Frame :=
  {key := String.mk (r.front ++ [v]),lead := r.front,last := v,ending := LostStop.ending s}

def join (r : Root) (v : Char) (s : Text) (d : Dental) :=
  r.front ++ v :: (match d with | .t => s | .n => 'n' :: s.tail)

open FinalConsonants in
def testAt (r : Root) (v : Char) (s : Text) (rule : NRule) (d : Dental) :=
  test (operations rule) ⟨site r v s,join r v s d⟩

open FinalConsonants in
theorem cluster_iff (r : Root) (v : Char) :
    testAt r v ['t','a'] .cluster .n = true ↔ v = 'A' ∧ r ≠ .ya := by
  have c : clusterProp r.front ↔ r ≠ .ya := by
    rw [← FinalConsonants.cluster_iff]
    cases r <;> decide
  rw [testAt,exactCluster.iff_spec]
  constructor
  · rintro ⟨_,_,⟨e,k,_⟩,_⟩
    exact ⟨e,c.mp k⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨rfl,'n',⟨rfl,c.mpr ok,rfl⟩,.inl ⟨rfl,.inr ⟨.inl (show 'A' ≠ 'd' by decide),rfl⟩⟩⟩

open FinalConsonants in
theorem optional_iff (r : Root) :
    testAt r 'A' ['t','a'] .optional .t = true ↔ r = .trai := by
  let q := site r 'A' ['t','a']
  have k : (q.key = "nud" ∨ q.key = "vid.vicAra" ∨ q.key = "und" ∨
      q.key = "trA" ∨ q.key = "GrA" ∨ q.key = "hrI") ↔ r = .trai := by
    unfold q
    cases r <;> decide
  rw [testAt,exactOptional.iff_spec]
  constructor
  · rintro ⟨_,_,⟨e,_⟩,_⟩
    exact k.mp e
  · intro e
    exact ⟨rfl,'t',⟨k.mpr e,.inr rfl⟩,.inl ⟨rfl,.inr ⟨.inr (by decide),rfl⟩⟩⟩

open FinalConsonants in
theorem veto_iff (r : Root) :
    testAt r 'A' ['t','a'] .block .t = true ↔ r = .dhyai := by
  let q := site r 'A' ['t','a']
  have k : (q.key = "DyA" ∨ q.key = "KyA" ∨ q.key = "pF" ∨ q.key = "mUrC" ∨
      q.key = "mad") ↔ r = .dhyai := by
    unfold q
    cases r <;> decide
  rw [testAt,exactProhibition.iff_spec]
  constructor
  · rintro ⟨_,_,⟨e,_⟩,_⟩
    exact k.mp e
  · intro e
    exact ⟨rfl,'t',⟨k.mpr e,rfl⟩,.inl ⟨rfl,.inr ⟨.inr (by decide),rfl⟩⟩⟩

def choose (r : Root) (v : Char) (s : Text) : List Dental :=
  if testAt r v s .block .t then [.t]
  else if testAt r v s .cluster .n then
    if testAt r v s .optional .t then [.n,.t] else [.n]
  else [.t]

def Permitted (r : Root) : Dental → Prop
  | .n => r = .dra ∨ r = .trai
  | .t => r ≠ .dra

theorem priority (r : Root) (d : Dental) :
    d ∈ choose r 'A' ['t','a'] ↔ Permitted r d := by
  cases r <;> cases d <;> simp [choose,veto_iff,cluster_iff,optional_iff,Permitted]

/- The final three sounds of the current joint are vowel, head and tail.
The preceding sound, even in yā, is recovered from this same joint. -/

def window (s d : Char) : ClusterChanges.Local :=
  let src := ClusterChanges.lit ((Grammar.Phonemes.readSound? s).getD .h)
  let tgt := ClusterChanges.lit ((Grammar.Phonemes.readSound? d).getD .h)
  ⟨{ClusterChanges.propose src [.plain .aa] with target := tgt},0,0⟩

def retro (w : Text) : Text :=
  match w.reverse with
  | a :: d :: 'A' :: s :: rest =>
      if ClusterChanges.separated (window s d)
      then (a :: 'R' :: 'A' :: s :: rest).reverse else w
  | _ => w

def dental (d : Dental) := B165.letter d.sound
def rhotic (r : Root) := r = .dra ∨ r = .trai
instance (r : Root) : Decidable (rhotic r) := by unfold rhotic; infer_instance

theorem retro_iff (r : Root) (d : Dental) :
    ClusterChanges.separated (window (r.front.getLast?.getD 'h') (dental d)) = true ↔
      rhotic r ∧ d = .n := by
  rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
    ← ClusterChanges.sound_iff,ClusterChanges.Changes]
  cases r <;> cases d <;> decide

def base (r : Root) (d : Dental) :=
  String.join (r.onset.map Initial.iast) ++ "ā" ++
    match d with | .t => "t" | .n => if rhotic r then "ṇ" else "n"

def spell (w : Text) := (Grammar.Phonemes.slpToIAST? (String.mk (retro w))).getD ""

theorem spelling (r : Root) (d : Dental) :
    spell (join r 'A' ['t','a'] d) = base r d ++ "a" := by
  have e : retro (join r 'A' ['t','a'] d) =
      if ClusterChanges.separated (window (r.front.getLast?.getD 'h') (dental d)) then
        r.front ++ ['A','R','a'] else r.front ++ ['A',dental d,'a'] := by
    cases r <;> cases d <;> rfl
  simp only [spell,e,retro_iff]
  cases r <;> cases d <;> rfl

structure Trace where
  vowel : Char
  suffix : Text
  head : Dental
  joint : Text
  deriving DecidableEq

def build (x : Input) (v : Char) (s : Text) (d : Dental) : Trace × Nominal.Request :=
  let w := join x.root v s d
  (⟨v,s,d,w⟩,⟨spell w,.masc,.nom,x.count⟩)

def issue (x : Input) :=
  if gate x then
    let v := vowel x.root (initial x)
    let s := heard x
    (choose x.root v s).map (build x v s)
  else []

def expected (r : Root) (d : Dental) : Trace :=
  ⟨'A',['t','a'],d,r.front ++ ['A',dental d,'a']⟩

def request (x : Input) (d : Dental) : Nominal.Request :=
  ⟨base x.root d ++ "a",.masc,.nom,x.count⟩

def Issued (x : Input) (t : Trace) (q : Nominal.Request) :=
  Domain x ∧ ∃ d, Permitted x.root d ∧ t = expected x.root d ∧ q = request x d

theorem formed (x : Input) (d : Dental) :
    build x 'A' ['t','a'] d = (expected x.root d,request x d) := by
  simp only [build,spelling]
  cases d <;> rfl

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.FinalConsonants | issue_iff | The current ā feeds the cluster test and identifies the keys for optional retention and obligatory retention.
-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ClusterChanges | issue_iff | Only a nasal proposal that survives both later qualifications can supply the target after r and ā.
theorem issue_iff (x : Input) (t : Trace) (q : Nominal.Request) :
    (t,q) ∈ issue x ↔ Issued x t q := by
  by_cases h : Domain x
  · obtain ⟨v,s⟩ := prepared x h
    simp only [issue,if_pos ((gate_iff x).mpr h),v,s,List.mem_map,priority,formed,Prod.mk.injEq,
      Issued,and_iff_right h]
    simp only [eq_comm]
  · simp [issue,gate_iff,h,Issued]

def witness (r : Root) : Dental := if r = .dra then .n else .t

theorem works (x : Input) (h : Domain x) :
    (expected x.root (witness x.root),request x (witness x.root)) ∈ issue x := by
  rw [issue_iff]
  refine ⟨h,_,?_,rfl,rfl⟩
  cases x.root <;> simp [witness,Permitted]

def stems : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Issued
  run := issue
  checked := issue_iff
  progress x := by
    constructor
    · intro h
      exact ⟨_,_,(issue_iff ..).mp (works x h)⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem parsed (r : Root) (d : Dental) :
    Retroflex.base? (base r d ++ "a") = some (base r d) := by
  cases r <;> cases d <;> rfl

theorem feeds : stems.Feeds (Nominal.grammar false) := by
  rintro x t q ⟨h,d,_,_,rfl⟩
  exact ⟨⟨_,(Nominal.parse_iff ..).mp (parsed x.root d)⟩,h.2.2.2⟩

def grammar := stems.chain (Nominal.grammar false) feeds

-- connects: Panini.Certified.ClusterChanges | Panini.Whole.Nominal | histories | The consonant recovered from the joined participle is preserved in the stem attached to the case ending.
theorem histories (x : Input) (t : Trace) (q : Nominal.Request) (p : Nominal.History) (w : String) :
    ((t,q,p),w) ∈ grammar.run x ↔ Issued x t q ∧ Nominal.Licenses q p w :=
  grammar.checked x (t,q,p) w

theorem continues {x : Input} {t : Trace} {q : Nominal.Request} (h : (t,q) ∈ issue x) :
    ∃ p w, ((t,q,p),w) ∈ grammar.run x :=
  stems.continues _ feeds h

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem empty (x : Input) (h : ¬ Domain x) : grammar.run x = [] := by
  cases e : grammar.run x with
  | nil => rfl
  | cons y ys => exact (h ((progress x).mpr (by rw [e]; simp))).elim

def ending (k : Nat) := if k = 1 then "aḥ" else if k = 2 then "au" else "āḥ"

theorem inflected (x : Input) (h : Domain x) (d : Dental) :
    (Nominal.grammar false).outputs (request x d) = [base x.root d ++ ending x.count] := by
  rw [Nominal.agreement]
  change (Grammar.Paradigm.derive? (base x.root d ++ "a") .masc .nom x.count).getD [] = _
  rw [Grammar.Paradigm.count_forms (parsed x.root d),if_neg (Nat.ne_of_gt h.2.2.2)]
  unfold ending
  split
  · cases x.root <;> cases d <;> rfl
  · split <;> cases x.root <;> cases d <;> rfl

theorem census (x : Input) (h : Domain x) :
    grammar.outputs x =
      (choose x.root 'A' ['t','a']).map fun d => base x.root d ++ ending x.count := by
  rw [grammar,Pass.outputs_chain]
  change ((issue x).map Prod.snd).flatMap _ = _
  obtain ⟨v,s⟩ := prepared x h
  simp only [issue,if_pos ((gate_iff x).mpr h),v,s,List.map_map,Function.comp_def,formed]
  cases e : x.root <;> simp [choose,veto_iff,cluster_iff,optional_iff,inflected x h,e]

def Word (x : Input) (w : String) :=
  Domain x ∧ ∃ d, Permitted x.root d ∧ w = base x.root d ++ ending x.count

-- connects: Panini.Certified.FinalConsonants | Panini.Whole.Nominal | sound_complete | Exactly the allowed consonant readings reach each positive nominative count, retaining the distinction at pause.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  by_cases h : Domain x
  · rw [census x h,Word,and_iff_right h,List.mem_map]
    simp only [priority,eq_comm]
  · simp [Pass.outputs,empty x h,Word,h]

/-- All scans are structural on finite data. One cluster test with two
lexical qualifications produces at most two continuations, each with
one retroflexion site and one nominative realization. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  by_cases h : Domain x
  · rw [census x h,List.length_map,choose]
    split
    · decide
    · split
      · split <;> decide
      · decide
  · simp [Pass.outputs,empty x h]

def sample (r : Root) (k : Nat := 1) : Input :=
  ⟨r,LostStop.past,LostStop.taught .kta,k,[]⟩

theorem cited :
    grammar.outputs (sample .dra) = ["drāṇaḥ"] ∧
    grammar.outputs (sample .trai) = ["trāṇaḥ","trātaḥ"] ∧
    grammar.outputs (sample .dhyai) = ["dhyātaḥ"] ∧
    grammar.outputs (sample .ya) = ["yātaḥ"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem predicted :
    grammar.outputs (sample .trai 2) = ["trāṇau","trātau"] ∧
    grammar.outputs (sample .dra 7) = ["drāṇāḥ"] :=
  ⟨rfl,rfl⟩

theorem priority_controls :
    testAt .trai 'E' ['t','a'] .cluster .n = false ∧
    testAt .trai 'A' ['t','a'] .cluster .n = true ∧
    testAt .dhyai 'A' ['t','a'] .cluster .n = true ∧
    testAt .dhyai 'A' ['t','a'] .block .t = true ∧
    testAt .ya 'A' ['t','a'] .cluster .n = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    issue {sample .dra with gap := ['i']} = [] ∧
    issue {sample .trai with citation := [LostStop.t,B008.oral .a]} = [] ∧
    issue {sample .trai with time := {LostStop.past with more := [⟨7,some 1⟩]}} = [] ∧
    issue (sample .dhyai 0) = [] ∧
    "drātaḥ" ∉ grammar.outputs (sample .dra) ∧
    "trānaḥ" ∉ grammar.outputs (sample .trai) ∧
    "dhyānaḥ" ∉ grammar.outputs (sample .dhyai) ∧
    "yānaḥ" ∉ grammar.outputs (sample .ya) := by
  rw [cited.1,cited.2.1,cited.2.2.1,cited.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩

end Panini.Whole.EndCluster
