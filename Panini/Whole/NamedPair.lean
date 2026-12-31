import Panini.Whole.FinalKap
import Panini.Whole.NameN
import Panini.Whole.Nominal

/-!
# Two nasal sites in the instrumental of a name in -nasa

Start before compounding, with two independently identified suP occurrences
in either input order. The qualifier relation determines the candidate
order. Competing classifications and naming evidence concern that ordered
pair, the latter also the external referent. Only the joined 2.2.24 route
and the qualifier alternative of 2.2.35 are requested. The first member is
an unchanged vowel-final qualifier. The standard of comparison, when
present, is already interpreted as a qualifier of the same internal
referent. No derivation of ellipsis, internal suP loss, first-member
alternations, locative extensions, independent order overrides or accents.

FinalKap's formation test is reusable. Its tail inventory starts too late
for 5.4.118, as proved below. NameN supplies the ordinary nas + ac route,
including its prādi exclusion and its reading of g in 8.4.3. We carry
the selected SLP1 stem into a new, externally assigned masculine
instrumental singular. The external case in the paraphrase does not
determine this inflection. We use Nominal's executable short-a operation
only at this cell, proving the resulting tail directly. This assumes
ordinary declension of the finished name, with no exceptional replacements.
There is no appeal to a general paradigm for compounds. The final s of
the replacement blocks the second retroflexion even after an internal ṇ.

Kāśikā and Nyāsa on the constructions and the dru and go contrasts
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.118.htm
Kāśikā on ṭā to ina after short a, vowel contact and the two nasal sites
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.3.htm

The instrumental forms are predictions. Arbitrary phone lists give
structural tests only. No prādi, alternative khura/khara, Vedic or free
phrase derivations are claimed.
-/

namespace Panini.Whole.NamedPair

open Batch Certified Integration Grammar.Phonemes
open B126 (Form)

/-! A final result of the later 5.4 window cannot be the missing nose
replacement, even if that window returned the unchanged input. -/

theorem outside (i : FinalKap.Input) (t : FinalKap.Trace) (o : CompoundTails.Output)
    (h : (t,o) ∈ FinalKap.enumerate i) : o.2 ≠ some .nas := by
  simp only [FinalKap.enumerate,List.mem_ite_nil_right,FinalKap.paths,List.mem_append,
    List.mem_map,List.mem_flatMap] at h
  rcases h.2 with ⟨⟨_,_⟩,a,eq⟩ | ⟨_,_,_,a,eq⟩
  · cases eq
    simp only [FinalKap.early,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
      FinalKap.trial,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain ⟨r,_,_,⟨e,_⟩,rfl,rfl⟩ := a
    rcases e with rfl | rfl
    · cases r <;> simp [FinalKap.edit,FinalKap.changed]
    · simp [CompoundTails.retain]
  · cases eq
    unfold FinalKap.survive at a
    split at a
    · split at a
      · rw [List.mem_singleton.mp a]
        simp [CompoundTails.retain]
      · split at a <;> simp at a
        · rcases a with rfl | rfl <;> simp [FinalKap.appended,CompoundTails.retain]
        · rw [a]
          simp [FinalKap.appended]
    · simp at a

-- connects: Panini.Whole.FinalKap | Panini.Whole.NameN | obstruction | No completion of the kap window can supply the nas edit required by the ordinary name route.
theorem obstruction (i : FinalKap.Input) (t : FinalKap.Trace) (x : NameN.Input) :
    (t,CompoundEnd.present (NameN.node x) NameN.nasAc) ∉ FinalKap.enumerate i :=
  fun h => outside _ _ _ h rfl

structure Token where
  id : Nat
  sounds : Form
  ref : Nat
  slot : Option B023.Vibhakti := some .nom

def Token.word (a : Token) : FinalKap.Token :=
  (⟨a.id,NameN.key a.sounds,a.slot⟩,a.ref)

def Token.member (a : Token) : Coordination.Member :=
  {id := a.id, sounds := a.sounds.map NameN.code, slot := a.slot}

structure Input where
  a : Token
  b : Token
  qualifier : Nat
  target : Nat
  links : List (Nat × Nat × B023.Vibhakti)
  names : List (Nat × Nat × Nat)
  prior : Coordination.Record := []

def left (x : Input) := if x.a.id = x.qualifier then x.a else x.b
def right (x : Input) := if x.a.id = x.qualifier then x.b else x.a
def designation (x : Input) := (x.target,(left x).id,(right x).id)

def pair (x : Input) : FinalKap.Input :=
  {left := (left x).word,right := (right x).word,target := x.target,
   links := x.links, prior := x.prior, name := x.names.contains (designation x)}

def order (x : Input) : Coordination.Ordering :=
  {kind := .bahuvrihi,members := [x.a.member,x.b.member],
   proposed := [(left x).member,(right x).member],adjectives := [x.qualifier]}

def Shared (x : Input) :=
  (left x).id ≠ (right x).id ∧ (left x).slot = some .nom ∧
  (right x).slot = some .nom ∧ (left x).ref = (right x).ref ∧
  (left x).ref ≠ x.target ∧
  (∃ c, ((left x).ref,x.target,c) ∈ x.links ∧ c ≠ .nom) ∧
  (∀ k, (k,[(left x).id,(right x).id]) ∉ x.prior)

theorem valid_iff (x : Input) : FinalKap.valid (pair x) = true ↔ Shared x := by
  rw [FinalKap.valid_iff]
  simp only [FinalKap.Valid,CompoundLimits.Internal,CompoundLimits.OtherCase,
    CompoundLimits.Group.ids,FinalKap.group,pair,Token.word,List.nil_append,
    List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.nodup_cons,List.mem_singleton,List.nodup_nil,not_false_eq_true,
    List.not_mem_nil,and_true,Coordination.Residual,List.forall_mem_cons,
    List.forall_mem_nil,forall_eq]
  constructor
  · rintro ⟨⟨_,u,d,⟨⟨m,rfl⟩,n,r⟩,h⟩,k,p⟩
    exact ⟨k,m,n,r.symm,d,h,p⟩
  · rintro ⟨k,m,n,r,d,h,p⟩
    exact ⟨⟨by decide,_,d,⟨⟨m,rfl⟩,n,r.symm⟩,h⟩,k,p⟩

theorem preserves (x : Input) : Coordination.Preserves (order x) := by
  apply (Coordination.permutation_iff _).mp
  have p : (order x).members.Perm (order x).proposed := by
    by_cases e : x.a.id = x.qualifier
    · simp [order,left,right,e]
    · simpa [order,left,right,e] using List.Perm.swap x.b.member x.a.member []
  rw [Coordination.permutation,Bool.and_eq_true]
  exact ⟨rfl,decide_eq_true p⟩

def join (x : Input) := FinalKap.valid (pair x) && Coordination.locOrQualifier (order x)

-- connects: Panini.Whole.FinalKap | Panini.Certified.Coordination | join_iff | The ordinary shared nominatives rule out the locative alternative of the order directive.
theorem join_iff (x : Input) :
    join x = true ↔ Shared x ∧ (left x).id = x.qualifier := by
  rw [join,Bool.and_eq_true,valid_iff,Coordination.exactLocative.iff_spec]
  apply and_congr_right
  intro h
  rw [Coordination.locSpec,Coordination.First,and_iff_right (preserves x)]
  simp [order,Token.member,h.2.1]

def nose : Form := [.p .n,.aa,.p .s,.p .i,.p .k,.aa]

def node (x : Input) : NameN.Input :=
  let f := FinalKap.frame (pair x)
  {left := (left x).sounds, right := f.right, kind := f.kind, named := f.name}

def Domain (x : Input) :=
  Shared x ∧ (left x).id = x.qualifier ∧ designation x ∈ x.names ∧
  (right x).sounds = nose ∧ NameN.OpenEnd (left x).sounds ∧
  NameN.key (left x).sounds ≠ "sTUla" ∧
  NameN.key (left x).sounds ∉ CompoundSuffixes.prefixes

theorem nose_iff (xs : Form) : NameN.key xs = "nAsikA" ↔ xs = nose := by
  have key (ys : Form) : slp (ys.map from126) = NameN.key ys := by
    simp [slp,NameN.key,List.map_map,NameN.code,Function.comp_def]
  constructor
  · intro h
    have e : slp (xs.map from126) = slp (nose.map from126) := by
      rw [key,h]
      rfl
    have p := congrArg (List.map to126) (slp_injective e)
    simpa only [(form_roundtrip [] xs).2,(form_roundtrip [] nose).2] using p
  · rintro rfl
    rfl

-- connects: Panini.Whole.FinalKap | Panini.Whole.NameN | bridge | The actual ordered phones must supply nāsikā, with a naming record on that exact external referent and those occurrences.
theorem bridge (x : Input) :
    join x = true ∧ NameN.Domain (node x) ↔ Domain x := by
  simp only [join_iff,NameN.Domain,node,FinalKap.frame,pair,Token.word,List.contains_iff,
    nose_iff,Domain,true_and]
  exact ⟨fun ⟨⟨h,q⟩,a,n,r,b⟩ => ⟨h,q,n,r,a,b⟩,fun ⟨h,q,n,r,a,b⟩ => ⟨⟨h,q⟩,a,n,r,b⟩⟩

/-! ## Check the spelling handoff on the entire phone alphabet -/

def latin (xs : Form) := Nasal.spell (xs.map from126)
def base (xs : Form) (z : Char) := latin xs ++ (if z = 'R' then "ṇas" else "nas")
def request (xs : Form) (z : Char) : Nominal.Request :=
  ⟨base xs z ++ "a",.masc,.instr,1⟩

def read (s : String) : Nominal.Request :=
  ⟨(slpToIAST? s).getD "",.masc,.instr,1⟩

private theorem encoded (xs : Form) (sound : Sound) :
    NameN.stem xs (Strong.slp (.listed sound)) =
      slp (xs.map from126 ++ [.listed sound,.listed .a,.listed .s,.listed .a]) := by
  simp only [NameN.stem,slp,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

private theorem latin_append (xs ys : B163.Stem) :
    Nasal.spell (xs ++ ys) = Nasal.spell xs ++ Nasal.spell ys := by
  apply String.ext
  simp only [spell_data,List.flatMap_append,String.data_append]

theorem decode (xs : Form) (z : Char) (h : NameN.Choose xs z) :
    read (NameN.stem xs z) = request xs z := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rw [show NameN.stem xs 'R' = _ from encoded xs .«ṇ»]
    simp only [read,slpToIAST?,slp_roundtrip,Option.map,Option.getD,
      latin_append,request,base,latin,String.append_assoc]
    rfl
  · rw [show NameN.stem xs 'n' = _ from encoded xs .n]
    simp only [read,slpToIAST?,slp_roundtrip,Option.map,Option.getD,
      latin_append,request,base,latin,String.append_assoc]
    rfl

private theorem alphabet (xs : Form) : Retroflex.supported (latin xs) = true := by
  have one (p : B163.Phone) : (Nasal.iast p).data.all Retroflex.iast = true := by
    cases p with
    | listed sound => cases sound <;> decide
    | _ => decide
  rw [Retroflex.supported,latin,spell_data,List.all_eq_true]
  intro c h
  obtain ⟨p,_,e⟩ := List.mem_flatMap.mp h
  exact (List.all_eq_true.mp (one p)) c e

theorem parses (xs : Form) (z : Char) :
    Nominal.BaseOf (request xs z).stem (base xs z) := by
  have good := List.all_eq_true.mp (alphabet xs)
  constructor
  · rw [request,String.data_append]
  constructor
  · unfold base
    split <;> simp [String.data_append]
  · intro c h
    rw [base,String.data_append,List.mem_append] at h
    rcases h with h|h
    · exact List.contains_iff.mp (good c h)
    · have ok : ((if z = 'R' then "ṇas" else "nas") : String).data.all Retroflex.iast = true := by
        split <;> decide
      exact List.contains_iff.mp ((List.all_eq_true.mp ok) c h)

theorem blocked (xs : Form) (z : Char) :
    Retroflex.nasalAfter (base xs z ++ "e") = 'n' ∧
    Retroflex.nasalAfter (base xs z) = 'n' := by
  rw [Grammar.Paradigm.transparent_e]
  have tail : ∀ a : String, Retroflex.nasalAfter (a ++ "s") = 'n' := by
    intro a
    simp only [Retroflex.nasalAfter,String.data_append,show "s".data = ['s'] from rfl,
      List.map_append,List.map_cons,List.map_nil,B197.inPada,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,B197.scan]
    rfl
  have stop : Retroflex.nasalAfter (base xs z) = 'n' := by
    unfold base
    split
    · simpa only [String.append_assoc] using tail (latin xs ++ "ṇa")
    · simpa only [String.append_assoc] using tail (latin xs ++ "na")
  exact ⟨stop,stop⟩

-- connects: Panini.Whole.Nominal | Panini.Grammar.Paradigm | instrumental | The actual nas replacement ends in an opaque s. Its instrumental suffix therefore has dental n for both possible internal outcomes.
theorem instrumental (xs : Form) (z : Char) :
    (Nominal.grammar false).outputs (request xs z) = [base xs z ++ "ena"] := by
  rw [Nominal.agreement,Grammar.Paradigm.count_forms ((Nominal.parse_iff ..).mpr (parses xs z))]
  change Grammar.Paradigm.forms (base xs z) .masc .instr .sg = _
  rw [Grammar.Paradigm.forms,(blocked xs z).2]
  rfl

/-! ## End-to-end histories -/

abbrev Trace := CompoundEnd.Edge × NameN.Joint × Char

def prepare (x : Input) : List (Trace × Nominal.Request) :=
  if join x then (NameN.grammar.run (node x)).map fun p => (p.1,read p.2)
  else []

def Ready (x : Input) (t : Trace) (m : Nominal.Request) :=
  Domain x ∧ t.1 = NameN.nasAc ∧ t.2.1 = ⟨(left x).sounds,NameN.nasa⟩ ∧
  NameN.Choose (left x).sounds t.2.2 ∧ m = request (left x).sounds t.2.2

-- connects: Panini.Whole.FinalKap | Panini.Whole.NameN | prepare_iff | Each admitted permutation provides its own trigger interval and exact projected nas plus ac joint, then a readable inflection request.
theorem prepare_iff (x : Input) (t : Trace) (m : Nominal.Request) :
    (t,m) ∈ prepare x ↔ Ready x t m := by
  rcases t with ⟨e,j,z⟩
  simp only [prepare,List.mem_ite_nil_right,List.mem_map,Prod.exists,Prod.mk.injEq,
    NameN.exact_run]
  constructor
  · rintro ⟨p,_,_,_,_,⟨d,rfl,rfl,c,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨(bridge x).mp ⟨p,d⟩,rfl,rfl,c,decode _ _ c⟩
  · rintro ⟨d,e',j',c,h⟩
    obtain ⟨p,a⟩ := (bridge x).mpr d
    exact ⟨p,e,j,z,_,⟨a,e',j',c,rfl⟩,⟨rfl,rfl,rfl⟩,(decode _ _ c).trans h.symm⟩

def first : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Ready
  run := prepare
  checked := prepare_iff
  progress x := by
    constructor
    · intro h
      exact ⟨(NameN.nasAc,⟨(left x).sounds,NameN.nasa⟩,NameN.onset (left x).sounds),
        _,h,rfl,rfl,(NameN.onset_iff ..).mp rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : first.Feeds (Nominal.grammar false) := by
  rintro x t m ⟨_,_,_,_,rfl⟩
  exact ⟨⟨_,parses _ _⟩,Nat.zero_lt_one⟩

def grammar := first.chain (Nominal.grammar false) feeds

theorem sound_complete (x : Input) (t : Trace) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((t,m,h),w) ∈ grammar.run x ↔ Ready x t m ∧ Nominal.Licenses m h w :=
  grammar.checked x (t,m,h) w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {t : Trace} {m : Nominal.Request}
    (p : (t,m) ∈ prepare x) :
    ∃ h w, ((t,m,h),w) ∈ grammar.run x :=
  first.continues (Nominal.grammar false) feeds p

def Surface (x : Input) (w : String) :=
  Domain x ∧
  ((NameN.Reaches (left x).sounds ∧ w = latin (left x).sounds ++ "ṇasena") ∨
   (¬ NameN.Reaches (left x).sounds ∧ w = latin (left x).sounds ++ "nasena"))

-- connects: Panini.Whole.NameN | Panini.Whole.Nominal | words_iff | Recover the internal n decision and the independent external instrumental tail from one shared lexical and occurrence analysis.
theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  rw [grammar,Pass.outputs_chain,List.mem_flatMap]
  simp only [Pass.realizes (p := first)]
  constructor
  · rintro ⟨_,⟨_,d,_,_,c,rfl⟩,h⟩
    rw [instrumental,List.mem_singleton] at h
    refine ⟨d,?_⟩
    rcases c with ⟨r,e⟩|⟨r,e⟩
    · refine .inl ⟨r,?_⟩
      rw [h,e,base,String.append_assoc]
      rfl
    · refine .inr ⟨r,?_⟩
      rw [h,e,base,String.append_assoc]
      rfl
  · rintro ⟨d,⟨r,rfl⟩|⟨r,rfl⟩⟩
    · refine ⟨request _ 'R',⟨(NameN.nasAc,⟨(left x).sounds,NameN.nasa⟩,'R'),
        d,rfl,rfl,.inl ⟨r,rfl⟩,rfl⟩,?_⟩
      rw [instrumental,List.mem_singleton,base,String.append_assoc]
      rfl
    · refine ⟨request _ 'n',⟨(NameN.nasAc,⟨(left x).sounds,NameN.nasa⟩,'n'),
        d,rfl,rfl,.inr ⟨r,rfl⟩,rfl⟩,?_⟩
      rw [instrumental,List.mem_singleton,base,String.append_assoc]
      rfl

/-- Orientation is a single comparison. The remaining finite lists and
phone spans are traversed structurally, with no return to formation. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  have b : (prepare x).length ≤ 1 := by
    unfold prepare
    split
    · rw [List.length_map]
      exact NameN.bounded _
    · decide
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap _).length ≤ 1
  cases k : prepare x with
  | nil => simp
  | cons p ps =>
    rw [k,List.length_cons] at b
    have nil : ps = [] := List.length_eq_zero_iff.mp (by omega)
    have h := (prepare_iff x p.1 p.2).mp (by rw [k]; simp)
    simp [nil,h.2.2.2.2,instrumental]

def sample (xs : Form) : Input :=
  {a := ⟨2,nose,5,some .nom⟩, b := ⟨1,xs,5,some .nom⟩,
   qualifier := 1,target := 7,links := [(5,7,.gen)],names := [(7,1,2)]}

def tree := sample [.p .d,.p .r,.p .u]
def cow := sample [.p .g,.p .o]

theorem witnesses :
    grammar.outputs tree = ["druṇasena"] ∧
    grammar.outputs {tree with a := tree.b,b := tree.a} = ["druṇasena"] ∧
    grammar.outputs cow = ["gonasena"] ∧
    grammar.outputs {tree with prior := [(.tatpurusa,[2,1])]} = ["druṇasena"] := by
  decide +kernel

theorem controls :
    grammar.outputs {tree with prior := [(.tatpurusa,[1,2])]} = [] ∧
    grammar.outputs {tree with a := {tree.a with ref := 6}} = [] ∧
    grammar.outputs {tree with b := {tree.b with slot := some .loc}} = [] ∧
    grammar.outputs {tree with links := [(5,7,.nom)]} = [] ∧
    grammar.outputs {tree with names := [(8,1,2)]} = [] ∧
    grammar.outputs {tree with qualifier := 2,names := [(7,2,1)]} = [] ∧
    grammar.outputs {tree with qualifier := 3} = [] ∧
    grammar.outputs (sample [.p .p,.p .r,.p .a]) = [] ∧
    grammar.outputs (sample [.p .m,.p .«ṛ»,.p .g,.p .a]) = ["mṛganasena"] ∧
    "druṇaseṇa" ∉ grammar.outputs tree ∧ "drunasena" ∉ grammar.outputs tree := by
  rw [witnesses.1]
  decide +kernel

end Panini.Whole.NamedPair
