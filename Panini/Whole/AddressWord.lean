import Panini.Whole.Address
import Panini.Whole.Citation

/-!
# The masculine short-a vocative at pause

Use the actual affix selected for the count. The ordinary pre-pause
formation applies in the dual and plural. In the singular change
the pre-pause result before applying the pause rules. The input code
spells the base without its final a in SLP1.
-/

namespace Panini.Whole.Address
open Batch Certified Cases
open B063 (Count Case)
open CaseAssignment (Graph Query Reads)
open Genitives (Act Addressee)
open Nominal (Affixed Tail)

structure Input where
  code : String
  stem : String
  count : Nat
  acts : Acts

def lexeme (x : Input) : Citation.Lexeme := ⟨x.code,x.stem,.masc⟩
def request (x : Input) : Nominal.Request := ⟨x.stem,.masc,.nom,x.count⟩

def Ready (x : Input) (b : String) (n : Count) :=
  Citation.Valid (lexeme x) b ∧ Nominal.Numbered x.count n ∧ Addressee x.acts

def before : Count → String
  | .sg => "a"
  | .du => "au"
  | .pl => "ās"

def ending : Count → String
  | .sg => "a"
  | .du => "au"
  | .pl => "āḥ"

structure History where
  index : Fin 21
  affix : Affixed
  lost : Bool
  contact : Tail
  pause : String × Bool
  deriving DecidableEq, Repr

def adjust (d : Bool) (t : Tail) : Tail :=
  if d && t.text == "as" then ⟨t.base,"a"⟩ else t

def finish (i : Fin 21) (a : Affixed) (d : Bool) (p : Tail) :=
  (Nominal.spellings (adjust d p)).map fun (t,w) => (History.mk i a d (adjust d p) t,w)

def emit (g : Acts) (i : Fin 21) (a : Affixed) :=
  let q : Query Acts := ⟨g,a.num,a.cas,a.suffix⟩
  if calling q then
    (Nominal.compute false a).flatMap fun (_,p) => finish i a (drops q) p
  else []

def run (x : Input) : List (History × String) :=
  (Nominal.produce (request x)).toList.flatMap fun (i,a) =>
    if Grammar.Phonemes.slpToIAST? x.code = some a.base then emit x.acts i a else []

def history (x : Input) (b : String) (n : Count) : History :=
  ⟨Nominal.cellIndex .nom n,Nominal.attachAt (request x) b n,decide (n = .sg),
    ⟨b,before n⟩,(ending n,Nominal.scan b)⟩

theorem spelling (b : String) (n : Count) :
    Nominal.spellings ⟨b,before n⟩ =
    [((ending n,Nominal.scan b),b ++ ending n)] := by
  cases n <;> cases t : Nominal.scan b <;>
    simp only [Nominal.spellings,t] <;> rfl

theorem classified (x : Input) (b : String) (n : Count) :
    emit x.acts (Nominal.cellIndex .nom n) (Nominal.attachAt (request x) b n) =
    if calling (call x.acts n) then [(history x b n,b ++ ending n)] else [] := by
  unfold emit
  simp only [Nominal.computed,Nominal.attachAt,request,if_true,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  change (if calling (call x.acts n) then finish _ _ (drops (call x.acts n)) _ else []) = _
  split
  · rename_i h
    have u := (admits ..).mp h
    have d : drops (call x.acts n) = decide (n = .sg) :=
      Bool.eq_iff_iff.mpr (by rw [deleted,decide_eq_true_eq,and_iff_right u])
    have q : adjust (decide (n = .sg)) ⟨b,Nominal.underlying .masc .nom n⟩ = ⟨b,before n⟩ := by
      cases n <;> rfl
    rw [d,finish,q,spelling]
    rfl
  · rfl


def All (x : Input) (h : History) (w : String) :=
  ∃ b n, Ready x b n ∧ h = history x b n ∧ w = b ++ ending n

theorem complete (x : Input) (h : History) (w : String) :
    (h,w) ∈ run x ↔ All x h w := by
  simp only [run,Nominal.selected,request,List.mem_flatMap,Prod.exists,
    Option.mem_toList,Option.mem_def,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨i,a,⟨b,e,n,j,rfl,rfl⟩,p⟩
    split at p
    · rename_i g
      erw [classified x b n] at p
      split at p
      · rename_i u
        obtain ⟨r,s⟩ := Prod.mk.inj (List.mem_singleton.mp p)
        exact ⟨b,n,⟨⟨g,(Nominal.parse_iff ..).mp e⟩,(Nominal.column ..).mp j,
          (admits ..).mp u⟩,r,s⟩
      · contradiction
    · contradiction
  · rintro ⟨b,n,⟨⟨g,e⟩,j,p⟩,rfl,rfl⟩
    refine ⟨_,_,⟨b,(Nominal.parse_iff ..).mpr e,n,(Nominal.column ..).mpr j,rfl,rfl⟩,?_⟩
    erw [if_pos g,classified x b n,if_pos ((admits ..).mpr p)]
    exact List.mem_singleton_self _

def Domain (x : Input) :=
  (∃ b, Citation.Valid (lexeme x) b) ∧ 0 < x.count ∧ Addressee x.acts

def grammar : Pass Input History String where
  accepts := Domain
  allows := All
  run := run
  checked := complete
  progress x := by
    rw [Domain,Alternating.has_number]
    exact ⟨fun ⟨⟨b,e⟩,⟨n,j⟩,p⟩ => ⟨_,_,b,n,⟨e,j,p⟩,rfl,rfl⟩,
      fun ⟨_,_,b,n,⟨e,j,p⟩,_⟩ => ⟨⟨b,e⟩,⟨n,j⟩,p⟩⟩

end Panini.Whole.Address
