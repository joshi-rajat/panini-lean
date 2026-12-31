import Panini.Whole.FinalKap
import Panini.Whole.FinalLoss
import Panini.Certified.WordJoins
import Panini.Certified.FirstMembers
import Panini.Certified.InitialGrade

/-!
# An altar with one, two or three courses

Kāśikā on citeḥ kapi gives ekacitīkaḥ, dvicitīkaḥ and tricitīkaḥ.
Nyāsa there analyses ekā citir asya as a bahuvrīhi with puṃvat and
residual kap. Bālamanoramā identifies the altar and explains the dual.
The numbering within some glosses differs by one from the project.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.34.htm
Kāśikā 2.2.24, 5.4.154–155, 7.4.13–14. The name veto is on residual
kap. The technical identity still matters when its audible part is ka.
The shortening test is on the terminal constituent before fusion.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm

Scope. Ordered nominative tokens 1 and 2, a cardinal and feminine citi,
in the joined possessive reading. Reference IDs and competing analyses
are for this reading. Inner case loss, the numeral stems dvi and tri,
and the masculine singular non-vocative nominative of the whole are
given. No independent samāsānta outside FinalKap, nadī designation,
other suffix, special Vedic reading, pitch or external sandhi. The
bare outcomes and the hypothetical naming control are predictions.
FinalKap stops at the marked suffix. LengthJoin treats different sites.
Here 6.3.127 inherits length, and only the actually selected kap both
licenses it and protects the resulting ī at the subsequent junction.
-/

namespace Panini.Whole.SacredLength

open Certified
open Derivation

inductive Courses where
  | one | two | three
  deriving DecidableEq

def cardinal : Courses → String
  | .one => "eka"
  | .two => "dvi"
  | .three => "tri"

def number : Courses → CompoundTails.Number
  | .one => .sg
  | .two => .du
  | .three => .pl

structure Input where
  count : Courses
  counted : Nat
  layers : Nat
  altar : Nat
  belongs : List (Nat × Nat)
  previous : Coordination.Record := []
  name : Bool := false

def scene (x : Input) : FinalKap.Input :=
  {left := (⟨1,cardinal x.count,some .nom⟩,x.counted)
   right := (⟨2,"citi",some .nom⟩,x.layers)
   target := x.altar
   links := x.belongs.map fun p => (p.1,p.2,.gen)
   prior := x.previous
   numeral := true
   name := x.name
   a := {finalFeminine := true, finalNumber := number x.count}}

def Eligible (x : Input) : Prop :=
  x.counted = x.layers ∧ x.layers ≠ x.altar ∧
  (x.layers,x.altar) ∈ x.belongs ∧ ∀ k, (k,[1,2]) ∉ x.previous

theorem eligible_iff (x : Input) : FinalKap.valid (scene x) = true ↔ Eligible x := by
  rw [FinalKap.valid_iff]
  simp [FinalKap.Valid,CompoundLimits.Internal,FinalKap.group,scene,
    CompoundLimits.Group.ids,CompoundLimits.OtherCase,Coordination.Residual,Eligible]
  constructor
  · rintro ⟨⟨n,h,⟨hl,hr⟩,_,⟨a,b,mem,ha,hb,_⟩,_⟩,e⟩
    rw [ha,hb] at mem
    exact ⟨hl.trans hr.symm,hr ▸ h,hr ▸ mem,e⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨_,b,⟨a,rfl⟩,.gen,⟨_,_,c,rfl,rfl,rfl⟩,by decide⟩,d⟩

def agreement (x : Input) : WordJoins.FQuery :=
  ⟨{form := "ekā", masculine := [(0,"eka")], site := .member .bahuvrihi,
    next := "citi", firstRef := x.counted, nextRef := x.layers, nextFeminine := true},"eka"⟩

def first (x : Input) :=
  if x.count = .one then
    if WordJoins.masculine WordJoins.agreement (agreement x)
    then (agreement x).result else (agreement x).f.form
  else cardinal x.count

theorem first_ready (x : Input) (h : Eligible x) : first x = cardinal x.count := by
  have ok : WordJoins.masculine WordJoins.agreement (agreement x) = true := by
    rw [WordJoins.exactAgreement.iff_spec]
    exact ⟨⟨rfl,rfl,List.mem_cons_self⟩,⟨_,rfl⟩,h.1,rfl,rfl,
      show "citi" ∉ Batch.B145.priyadi by decide⟩
  simp only [first,ok,if_true]
  split
  · next hc => rw [hc]; rfl
  · rfl

/- The residual diagnosis depends only on the lexical window. The
unbounded possession graph and the prior compound analysis are checked
separately. In particular no Boolean "is residual" enters the interface. -/
set_option maxHeartbeats 1000000 in
private theorem window (x : Input) :
    FinalKap.early (scene x) = [] ∧
    FinalKap.offer (scene x) .series = false ∧
    FinalKap.offer (scene x) .inFinal = false ∧
    FinalKap.offer (scene x) .nadiOrR = false ∧
    FinalKap.offer (scene x) .residual = true := by
  rcases x with ⟨(_|_|_),_,_,_,_,_,(_|_)⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem veto (x : Input) : FinalKap.veto (scene x) .residual = x.name := by
  have h := (FinalKap.offer_iff _ _).mp (window x).2.2.2.2
  rw [Bool.eq_iff_iff,FinalKap.veto_iff _ _ h]
  simp [FinalKap.Barred,scene]

abbrev Site := String × Option String

/-- Read the actual last constituent, including the technical marker.
The trace records presence of an affix, independently of the origin
record on the offer. The bare member does not count as an affix. -/
def transfer (x : Input) (o : CompoundTails.Output) : Bool × Site :=
  match o.1.items.getLast? with
  | some (.suffix (.further k)) => (true,first x,some k)
  | _ => (false,first x,none)

def launch (x : Input) :=
  (FinalKap.enumerate (scene x)).map fun p => transfer x p.2

def next (n : Courses) (k : Bool) : Site :=
  (cardinal n,if k then some "kap" else none)

def choices (x : Input) : List Bool := if x.name then [false] else [true,false]

private theorem choices_iff (x : Input) (k : Bool) :
    k ∈ choices x ↔ (k = true → x.name = false) := by
  cases k <;> cases hn : x.name <;> simp [choices,hn]

theorem launched (x : Input) (h : Eligible x) :
    launch x = (choices x).map fun k => (k,next x.count k) := by
  obtain ⟨a,b,c,d,e⟩ := window x
  have plus : transfer x (FinalKap.appended (scene x)) = (true,next x.count true) := by
    change (true,first x,some "kap") = _
    rw [first_ready x h]
    rfl
  have bare : transfer x (CompoundTails.retain (FinalKap.frame (scene x))) =
      (false,next x.count false) := by
    change (false,first x,none) = _
    rw [first_ready x h]
    rfl
  simp only [launch,FinalKap.enumerate,(eligible_iff x).mpr h,if_true,
    FinalKap.paths,FinalKap.origins,List.flatMap_cons,List.flatMap_nil,
    FinalKap.survive,a,b,c,d,e,veto]
  cases hn : x.name <;> simp [choices,hn,plus,bare]

def Source (x : Input) (k : Bool) (s : Site) :=
  Eligible x ∧ (k = true → x.name = false) ∧ s = next x.count k

-- connects: Panini.Whole.FinalKap | Panini.Certified.WordJoins | launch_iff | The same reference agreement licenses the first-member realization and controls an actual residual compound proposal with the naming veto.
theorem launch_iff (x : Input) (k : Bool) (s : Site) :
    (k,s) ∈ launch x ↔ Source x k s := by
  by_cases h : Eligible x
  · rw [launched x h,List.mem_map]
    constructor
    · rintro ⟨b,m,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨h,(choices_iff ..).mp m,rfl⟩
    · rintro ⟨_,g,rfl⟩
      exact ⟨k,(choices_iff ..).mpr g,rfl⟩
  · simp [launch,FinalKap.enumerate,eligible_iff,h,Source]

def compound : Pass Input Bool Site where
  accepts := Eligible
  allows := Source
  run := launch
  checked := launch_iff
  progress x := by
    constructor
    · exact fun h => ⟨false,_,h,by simp,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! ## The marked and audible suffix at the citi junction -/

def stretch (k : Option String) : FirstMembers.Stretch :=
  ⟨{key := "citi",front := [.p .c,.p .i,.p .t],last := .p .i,
    following := match k with
      | some key => .suffix key
      | none => .ending .nominative},
    [.p .c,.p .i,.p .t,.ii]⟩

def long (k : Option String) := FirstMembers.lengthen FirstMembers.fireAltar (stretch k)

theorem long_iff (k : Option String) : long k = true ↔ k = some "kap" := by
  rw [long,FirstMembers.exactAltar.iff_spec]
  have enlarged : FirstMembers.Long (stretch k) :=
    ⟨rfl,.ii,rfl,.inr (.inl ⟨.inl rfl,rfl⟩)⟩
  rw [FirstMembers.Altar,and_iff_right enlarged]
  cases k <;> simp [stretch]

open Batch.B008 (Phone oral)

def initialK : Phone := .c (.stop .velar .voiceless)
def finalP : Phone := .c (.stop .labial .voiceless)
def taught := [initialK,oral .a,finalP]
def secondary : Batch.B008.Domain := .affix true false
def initialSite : ItMarkers.Site := ⟨secondary,taught,0,[initialK],.mark,.other⟩
def finalSite : ItMarkers.Site := ⟨secondary,taught,2,[finalP],.mark,.other⟩
def deletion : ItMarkers.Deletion :=
  ⟨(Batch.B008.analyse secondary taught).map ItMarkers.block,Batch.B008.surface secondary taught⟩

def exposed :=
  if !ItMarkers.affixStart ItMarkers.lashaku initialSite &&
      ItMarkers.atEnd .mark finalSite && ItMarkers.erase deletion
  then (Markers.spell deletion.output).data else []

theorem exposed_eq : exposed = ['k','a'] := by
  have a : ¬ ItMarkers.startSpec ItMarkers.lashakuSpec initialSite := by
    rw [← ItMarkers.exactLashaku.iff_spec]
    decide
  have b := (ItMarkers.exactFinal.iff_spec finalSite).mp rfl
  have c := (ItMarkers.exactDeletion.iff_spec deletion).mp rfl
  unfold exposed
  rw [if_pos]
  · rfl
  · simp [← Bool.not_eq_true,ItMarkers.exactLashaku.iff_spec,ItMarkers.exactFinal.iff_spec,
      ItMarkers.exactDeletion.iff_spec,a,b,c]

/-- Ordinary ka is allowed as a control at the local junction only.
It is never a proposed ending in the possessive construction. -/
def exponent : Option String → List Char
  | some "kap" => exposed
  | some "ka" => ['k','a']
  | _ => []

def stem (v : Bool) : InitialGrade.Stem :=
  ⟨['c','i','t'],if v then .ii else .i,[]⟩

def query (k : Option String) (v : Bool) (o : List Char) : InitialGrade.Nominal :=
  ⟨stem v,.other (.nominal "citi"),
   if k = some "kap" then .kap else .other (k.getD ""),exponent k,o⟩

def shortened (v : Bool) := InitialGrade.spell (stem v) [InitialGrade.brief (stem v).v]
def ordinary (k : Option String) (v : Bool) := InitialGrade.ka (query k v (shortened v))
def protectedAt (k : Option String) (v : Bool) :=
  InitialGrade.kap (query k v (InitialGrade.source (stem v)))

theorem ordinary_iff (k : Option String) (v : Bool) :
    ordinary k v = true ↔ exponent k = ['k','a'] := by
  rw [ordinary,InitialGrade.exactKa.iff_spec,InitialGrade.Ka]
  refine and_iff_left ⟨?_,?_,(InitialGrade.reduced_iff ..).mp rfl⟩
  · cases v <;> simp [InitialGrade.AnFinal,query,stem]
  · simp [query]

theorem protected_iff (k : Option String) (v : Bool) :
    protectedAt k v = true ↔ k = some "kap" := by
  rw [protectedAt,InitialGrade.exactKap.iff_spec]
  by_cases h : k = some "kap" <;> cases v <;>
    simp [InitialGrade.Kap,InitialGrade.AnFinal,query,stem,h]

def effective (k : Option String) (v : Bool) :=
  if ordinary k v && !protectedAt k v then shortened v else InitialGrade.source (stem v)

-- connects: Panini.Certified.FirstMembers | Panini.Certified.InitialGrade | priority | Exactly the lengthening branch triggers both the short proposal on audible ka and protection of the long vowel by the marked suffix.
theorem priority (k : Option String) :
    (ordinary k (long k) = true ∧ protectedAt k (long k) = true ∧
     effective k (long k) = "citI".data) ↔ k = some "kap" := by
  constructor
  · exact fun h => (protected_iff ..).mp h.2.1
  · rintro rfl
    have l := (long_iff _).mpr (rfl : some "kap" = some "kap")
    have o := (ordinary_iff (some "kap") true).mpr exposed_eq
    have p := (protected_iff (some "kap") true).mpr rfl
    rw [l]
    exact ⟨o,p,by rw [effective,o,p]; rfl⟩

/-- Only upper-case I is non-IAST on the reachable SLP1 alphabet. -/
def body (k : Option String) :=
  (effective k (long k)).map (fun ch => if ch = 'I' then 'ī' else ch) ++ exponent k

theorem body_eq (k : Bool) :
    body (if k then some "kap" else none) = if k then "citīka".data else "citi".data := by
  cases k
  · have l : long none = false := Bool.eq_false_iff.mpr (by simp [long_iff])
    have o : ordinary none false = false := Bool.eq_false_iff.mpr (by simp [ordinary_iff,exponent])
    change body none = _
    rw [body,l,effective,o]
    rfl
  · change body (some "kap") = _
    rw [body,((priority _).mpr rfl).2.2,show exponent (some "kap") = ['k','a'] from exposed_eq]
    rfl

/-! ## The singular ending and the pause -/

def nominative :=
  if Address.strip (Batch.B063.sup .nom .sg)
  then (Markers.spell Address.deletion.output).data else []

theorem nominative_eq : nominative = ['s'] := by
  rw [nominative,if_pos ((Address.stripped _).mpr rfl)]
  rfl

def finish (s : Site) :=
  FinalLoss.pause (String.mk ((s.1.data ++ body s.2) ++ nominative))

private theorem at_pause (xs : List Char) :
    FinalLoss.pause (String.mk (xs ++ ['s'])) = String.mk (xs ++ ['ḥ']) := by
  symm
  apply (FinalLoss.pause_iff ..).mp
  right
  exact ⟨by simp, (xs,.ru), by simp [Pause.Ru], by simp [Pause.Visarga,Pause.Environment]⟩

def spelling (a : String) (k : Bool) :=
  a ++ (if k then "citīkaḥ" else "citiḥ")

-- connects: Panini.Certified.InitialGrade | Panini.Whole.FinalLoss | pausal | Preserve the effective quantity through nominal s and the ru to visarga change on the other side of the selected suffix.
theorem pausal (a : String) (k : Bool) :
    finish (a,if k then some "kap" else none) = spelling a k := by
  unfold finish
  simp only [nominative_eq,body_eq]
  rw [at_pause,List.append_assoc]
  cases k <;> rfl

def Speak (s : Site) (v : Bool) (w : String) :=
  s.2 = (if v then some "kap" else none) ∧ w = spelling s.1 v

def pronounce (s : Site) : List (Bool × String) :=
  if s.2 = some "kap" ∨ s.2 = none then [(long s.2,finish s)] else []

theorem pronounce_iff (s : Site) (v : Bool) (w : String) :
    (v,w) ∈ pronounce s ↔ Speak s v w := by
  obtain ⟨a,k⟩ := s
  have form (b : Bool) : long (if b then some "kap" else none) = b := by
    rw [Bool.eq_iff_iff,long_iff]
    cases b <;> decide
  constructor
  · unfold pronounce
    split
    · next h =>
        intro mem
        have e := List.mem_singleton.mp mem
        cases e
        change k = (if long k then some "kap" else none) ∧ finish (a,k) = _
        rcases (show k = some "kap" ∨ k = none from h) with h|h
        · subst k
          rw [show long (some "kap") = true from form true]
          exact ⟨rfl,pausal a true⟩
        · subst k
          rw [show long none = false from form false]
          exact ⟨rfl,pausal a false⟩
    · simp
  · rintro ⟨h,rfl⟩
    change k = _ at h
    subst k
    have g : (if v then some "kap" else none) = some "kap" ∨
        (if v then some "kap" else none) = none := by cases v <;> decide
    unfold pronounce
    rw [if_pos g]
    simp only [form,pausal,List.mem_singleton]

def sounds : Pass Site Bool String where
  accepts s := s.2 = some "kap" ∨ s.2 = none
  allows := Speak
  run := pronounce
  checked := pronounce_iff
  progress s := by
    constructor
    · rintro (h|h)
      · exact ⟨true,_,h,rfl⟩
      · exact ⟨false,_,h,rfl⟩
    · rintro ⟨(_|_),_,h,_⟩
      · exact .inr h
      · exact .inl h

theorem feeds : compound.Feeds sounds := by
  rintro x k s ⟨_,_,rfl⟩
  cases k
  · exact .inr rfl
  · exact .inl rfl

def grammar := compound.chain sounds feeds

def Reading (x : Input) (k : Bool) (w : String) :=
  Eligible x ∧ (k = true → x.name = false) ∧ w = spelling (cardinal x.count) k

-- connects: Panini.Whole.FinalKap | Panini.Certified.FirstMembers | sound_complete | Invert every joined analysis to obtain the actual inherited length, the surviving ending and the full spoken word from the possession facts.
theorem sound_complete (x : Input) (k : Bool) (s : Site) (v : Bool) (w : String) :
    ((k,s,v),w) ∈ grammar.run x ↔
      s = next x.count k ∧ v = k ∧ Reading x k w := by
  rw [grammar.checked]
  change (Source x k s ∧ Speak s v w) ↔ _
  constructor
  · rintro ⟨⟨h,e,rfl⟩,g,p⟩
    have hv : v = k := by cases k <;> cases v <;> simp_all [next]
    subst v
    exact ⟨rfl,rfl,h,e,p⟩
  · rintro ⟨rfl,rfl,h,e,p⟩
    exact ⟨⟨h,e,rfl⟩,rfl,p⟩

theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ k, Reading x k w := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨k,s,v⟩,w⟩,m,rfl⟩
    exact ⟨k,((sound_complete ..).mp m).2.2⟩
  · rintro ⟨k,h⟩
    exact ⟨((k,next x.count k,k),w),(sound_complete ..).mpr ⟨rfl,rfl,h⟩,rfl⟩

theorem progress (x : Input) :
    Eligible x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · exact fun h => ⟨_,(words_iff ..).mpr ⟨false,h,by simp,rfl⟩⟩
  · rintro ⟨w,hw⟩
    obtain ⟨_,h,_⟩ := (words_iff ..).mp hw
    exact h

theorem continues {x : Input} {k : Bool} {s : Site} (h : (k,s) ∈ launch x) :
    ∃ w, ((k,s,k),w) ∈ grammar.run x := by
  obtain ⟨v,w,t⟩ := compound.continues sounds feeds h
  have e := ((sound_complete ..).mp t).2.1
  exact ⟨w,e ▸ t⟩

private theorem one_word (n : Courses) (k : Bool) :
    sounds.outputs (next n k) = [spelling (cardinal n) k] := by
  have p := pausal (cardinal n) k
  cases k <;> simp only [Bool.false_eq_true,if_true,if_false] at p <;>
    simp [Pass.outputs,sounds,pronounce,next,p]

theorem alternatives (x : Input) (h : Eligible x) :
    grammar.outputs x = (choices x).map (spelling (cardinal x.count)) := by
  rw [grammar,Pass.outputs_chain]
  change ((launch x).map Prod.snd).flatMap sounds.outputs = _
  rw [launched x h]
  cases hn : x.name <;> simp [choices,hn,one_word]

/-- Two acyclic passes over finite lists. The lexical window is fixed,
the two graph searches are structural, and each branch has one word. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  by_cases h : Eligible x
  · have eq : (grammar.outputs x).length = (grammar.run x).length := List.length_map _
    rw [← eq,alternatives x h,List.length_map]
    cases hn : x.name <;> simp [choices,hn]
  · have no : grammar.run x = [] := by
      apply Classical.byContradiction
      intro g
      exact h ((grammar.productive x).mpr g)
    simp [no]

def sample (n : Courses) : Input :=
  {count := n,counted := 4,layers := 4,altar := 7,belongs := [(4,7)]}

theorem examples :
    grammar.outputs (sample .one) = ["ekacitīkaḥ","ekacitiḥ"] ∧
    grammar.outputs (sample .two) = ["dvicitīkaḥ","dvicitiḥ"] ∧
    grammar.outputs (sample .three) = ["tricitīkaḥ","tricitiḥ"] := by
  have h (n : Courses) : Eligible (sample n) := by simp [Eligible,sample]
  rw [alternatives _ (h .one),alternatives _ (h .two),alternatives _ (h .three)]
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    "ekacitikaḥ" ∉ grammar.outputs (sample .one) ∧
    grammar.outputs {sample .one with name := true} = ["ekacitiḥ"] ∧
    grammar.outputs {sample .one with counted := 3} = [] ∧
    grammar.outputs {sample .one with belongs := [(7,4)]} = [] ∧
    grammar.outputs {sample .one with previous := [(.tatpurusa,[1,2])]} = [] ∧
    effective (some "ka") true = "citi".data ∧
    effective (some "kap") true = "citI".data := by
  have rejected (x : Input) (h : ¬ Eligible x) : grammar.outputs x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun w hw => h ((progress x).mpr ⟨w,hw⟩)
  refine ⟨?_,?_,rejected _ ?_,rejected _ ?_,rejected _ ?_,rfl,rfl⟩
  · rw [examples.1]
    decide
  · rw [alternatives _ (by simp [Eligible,sample])]
    rfl
  · simp [Eligible,sample]
  · simp [Eligible,sample]
  · intro h
    exact h.2.2.2 .tatpurusa List.mem_cons_self

end Panini.Whole.SacredLength
