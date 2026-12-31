import Panini.Whole.AgendaStrategy

/-!
# Exact inversion of every adaptive schedule

A fixed strategy can choose a different order for each history.
Every desired completion can be preserved through that strategy,
and every actual run completes in exactly the number of open cells.
-/

namespace Panini.Whole.Agenda
open Bhuj (Main Choice)
open Integration

def readout : State → List Choice × String
  | [] => ([],"vrajati")
  | (_,none) :: s => readout s
  | (_,some (c,ys)) :: s =>
    let y := readout s
    (c :: y.1,String.join ys ++ y.2)

theorem final {x : Main} {s : State} {cs : List Choice}
    (h : Solves x s cs) (r : rank s = 0) :
    readout s = (cs,Bhuj.render (blocks s) cs) := by
  induction s generalizing cs with
  | nil => cases cs with
    | nil => rfl
    | cons => contradiction
  | cons a s ih =>
    rcases a with ⟨b,_|⟨c,ys⟩⟩
    · simp [rank] at r
    simp [rank] at r
    cases cs with
    | nil => contradiction
    | cons k cs =>
      obtain ⟨⟨u,d,f⟩,t⟩ := h
      obtain ⟨_,_,rfl⟩ := (Bhuj.trial ..).mp d
      simp [Fits] at f
      obtain ⟨rfl,rfl⟩ := f
      rw [readout,ih t r]
      rfl

abbrev History := Engine.Trace State Nat

theorem finishes {x : Main} {p : Strategy} {s t : State} {tr : History}
    (h : Engine.Legal (system x p) s tr t) (v : Viable x s) :
    tr.length = rank s ∧
      ∃ cs, Solves x s cs ∧ readout t = (cs,Bhuj.render (blocks s) cs) := by
  induction h with
  | stop a =>
    have z := (stop p v).mp a
    obtain ⟨cs,g⟩ := v
    exact ⟨z.symm,cs,g,final g z⟩
  | step m _ ih =>
    have e := ((chosen ..).mp m).2
    obtain ⟨l,cs,g,w⟩ := ih (progress e v)
    obtain ⟨_,a,b⟩ := change e
    exact ⟨by rw [List.length_cons,l,b],cs,back e g,by rwa [a]⟩

theorem build (x : Main) (p : Strategy) (s : State) (cs : List Choice)
    (h : Solves x s cs) : ∃ tr t, Engine.Legal (system x p) s tr t ∧
      readout t = (cs,Bhuj.render (blocks s) cs) := by
  by_cases z : rank s = 0
  · exact ⟨[],s,.stop ((stop p ⟨cs,h⟩).mpr z),final h z⟩
  · obtain ⟨t,m,g⟩ := keep (p.openCell s (Nat.pos_of_ne_zero z)) h
    obtain ⟨tr,u,l,w⟩ := build x p t cs g
    exact ⟨_,u,.step ((chosen ..).mpr ⟨rfl,m⟩) l,by rwa [(change m).2.1]⟩
termination_by rank s
decreasing_by
  have e := (change m).2.2
  omega

def run (p : Strategy) (r : Bhuj.Scene) :=
  if Bhuj.preflight r then
    (Engine.runs (system r.main p) (initial r.blocks)).map (fun q => readout q.2)
  else []

-- connects: Panini.Whole.AgendaEdit | Panini.Whole.BhujGrammar | exact | The scheduler is independent of the recursive spelling specification and may use earlier decisions.
theorem exact (p : Strategy) (r : Bhuj.Scene) (cs : List Choice) (w : String) :
    (cs,w) ∈ run p r ↔ Bhuj.Derives r.main r.blocks cs w := by
  have z : blocks (initial r.blocks) = r.blocks := by simp [blocks,initial,Function.comp_def]
  rw [Bhuj.normal]
  simp only [run,List.mem_ite_nil_right,Bhuj.preflight_iff,List.mem_map,Prod.exists,Engine.mem_runs]
  constructor
  · rintro ⟨a,tr,u,l,g⟩
    obtain ⟨_,ds,f,h⟩ := finishes l ((ready ..).mpr a)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (g.symm.trans h)
    exact ⟨(empty ..).mp f,by rw [z]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨tr,u,l,h⟩ := build r.main p _ _ ((empty ..).mpr a)
    exact ⟨Bhuj.safe a,tr,u,l,by rwa [z] at h⟩

end Panini.Whole.Agenda
