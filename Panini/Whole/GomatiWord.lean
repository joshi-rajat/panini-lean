import Panini.Whole.GomatiMarks

/-!
# A single path through possession, feminine formation and the nominative

The v-treatment is a late change to the already identified segment.
It cannot go back and change the evidence that licensed ṅīp.
In each case compute the full spelling from the lexical source and
the winning segment. No treatment of unrelated suffixes is asserted.
-/

namespace Panini.Whole.Gomati
open Batch Certified

def place (i : Item) : WordEndings.AffixSite :=
  {key := i.text,stem := i.sounds.map B126.Phone.p}

def change (i : Item) :=
  WordEndings.maVat (place i) || WordEndings.stopVat (place i)

theorem distribution (i : Item) : change i = true ↔ i = .tree := by
  rw [change,Bool.or_eq_true,WordEndings.exactMaVat.iff_spec,
      WordEndings.exactStopVat.iff_spec]
  cases i <;> simp [WordEndings.MaVatSpec,WordEndings.StopVatSpec,
    WordEndings.MatSite,WordEndings.NearMa,WordEndings.Ma,WordEndings.WithV,
    WordEndings.Jhay,WordEndings.EndsIn,place,Item.sounds,Item.text,WordEndings.yavaList,B126.Phone.radical]

def Item.expected : Item → String
  | .cow => "gomatī"
  | .tree => "vṛkṣavatī"
  | .barley => "yavamatī"

def surface (i : Item) (b : String) :=
  let suffix := if change i then "vat" else heard
  b ++ suffix ++ String.join ((AgeStem.audible .ngip).map AgeStem.spell)

theorem form (i : Item) : surface i i.text = i.expected := by
  have a : heard = "mat" := retained.2.2.2.2.2.1
  unfold surface
  cases i <;> simp only [distribution,reduceCtorEq,if_false,if_true,a] <;> rfl

def suLoss : LexicalChanges.LossSite :=
  ⟨[.p .t],.ii,.ngi,.su,false,.p .s,[],[.p .t,.ii]⟩

def ready (b : String) (record : List Char) :=
  permits b record && AgeStem.audible .ngip == [B008.oral .ii] &&
    EkaCopy.residue .nominative == [.c .s] && LexicalChanges.loss68 suLoss

def Licensed (b : String) (record : List Char) :=
  permits b record = true ∧
    AgeStem.Emission .ngip (AgeStem.pieces .ngip) (.ngip,[B008.oral .ii]) ∧
    LexicalChanges.EndingLoss suLoss

theorem ready_iff (b : String) (record : List Char) :
    ready b record = true ↔ Licensed b record := by
  have a := (AgeStem.emitted .ngip (AgeStem.pieces .ngip) (.ngip,[B008.oral .ii])).mpr ⟨rfl,rfl⟩
  have i : (AgeStem.audible .ngip == [B008.oral .ii]) = true := rfl
  have u : (EkaCopy.residue .nominative == [.c .s]) = true := rfl
  simp only [ready,Bool.and_eq_true,i,u,and_true,LexicalChanges.exactEnding.iff_spec,
    Licensed,a,true_and]

def generate (x : Claim) (record : List Char) :=
  (Possess.pipeline.outputs (scene x)).filterMap fun y =>
    if y.2 == .matup && ready y.1 record then some (surface x.item y.1) else none

theorem run_iff (x : Claim) (record : List Char) (w : String) :
    w ∈ generate x record ↔ Holds x ∧ Licensed x.item.text record ∧ w = x.item.expected := by
  simp only [generate,List.mem_filterMap,Prod.exists,Option.ite_none_right_eq_some,
    Bool.and_eq_true,beq_iff_eq,ready_iff,Option.some.injEq]
  constructor
  · rintro ⟨b,_,a,⟨rfl,h⟩,e⟩
    obtain ⟨t,rfl⟩ := (offered _ _).mp a
    exact ⟨t,h,e.symm.trans (form _)⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨_,_,(offered x _).mpr ⟨t,rfl⟩,⟨rfl,h⟩,form _⟩

def words (x : Claim) := generate x history

-- connects: Panini.Whole.Possess | Panini.Whole.StriyaSlot | exact | A matching bearer licenses matup, and the actual u marker licenses feminine ṅīp and nominative su.
-- connects: Panini.Certified.WordEndings | Panini.Certified.LexicalChanges | exact | The surviving feminine ī permits loss of s before the lexical choice of mat or vat is displayed.
theorem exact (x : Claim) (w : String) :
    w ∈ words x ↔ Holds x ∧ w = x.item.expected := by
  have a : Licensed x.item.text history :=
    ⟨(missing _).2.1,(AgeStem.emitted _ _ _).mpr ⟨rfl,rfl⟩,
      (LexicalChanges.exactEnding.iff_spec _).mp rfl⟩
  simp [words,run_iff,a]

theorem erasure (x : Claim) :
    generate x ['p'] = [] ∧ (words x ≠ [] ↔ Holds x) := by
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro w h
    have a := ((run_iff ..).mp h).2.1.1
    rw [(missing _).2.2] at a
    contradiction
  · constructor
    · intro h
      apply Classical.byContradiction
      intro n
      apply h
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun w m => n ((exact x w).mp m).1
    · intro t h
      have u := (exact x _).mpr ⟨t,rfl⟩
      simp [h] at u

theorem identifies (x y : Claim) (w : String) (a : w ∈ words x) (b : w ∈ words y) :
    x.item = y.item := by
  have h := ((exact _ _).mp a).2.symm.trans ((exact _ _).mp b).2
  cases e : x.item <;> cases f : y.item <;> rw [e,f] at h <;> first | rfl | contradiction

def sample (i : Item) : Claim :=
  {item := i,bearer := 4,records := [(i.text,4,.ordinary)]}

theorem examples :
    words (sample .cow) = ["gomatī"] ∧ words (sample .tree) = ["vṛkṣavatī"] ∧
    words (sample .barley) = ["yavamatī"] ∧
    words {sample .cow with bearer := 7} = [] ∧
    words {sample .cow with target := .nom} = [] ∧
    words {sample .cow with records := [("go",4,.affection)]} = [] := by
  decide +kernel

end Panini.Whole.Gomati
