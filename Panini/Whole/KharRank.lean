import Panini.Whole.KharOffers

/-!
# Resolving one junction, without merging rule identities

Smaller ranks take priority. Ties prefer 35, then 36, then 37,
then 34. We compare *all* numerical rankings including ties.
The reading of 37 in the certificate already excludes śar-para,
so 35 and 37 are never competing proposals here.
-/

namespace Panini.Whole.Khar

abbrev Rank := Rule → Nat
abbrev Bid := Rule × List Mark

def prefer (p : Rank) (old new : Bid) :=
  if new.2.isEmpty then old
  else if old.2.isEmpty || p new.1 ≤ p old.1 then new else old

def resolve (p : Rank) (i : Window) :=
  let d : Bid := (.dental,table i .dental)
  let b := prefer p d (.breath,table i .breath)
  let h := prefer p b (.hiss,table i .hiss)
  prefer p h (.cluster,table i .cluster)

inductive Overlap where
  | neither | cluster | hiss | bothCluster | bothHiss
  deriving DecidableEq, Repr

structure Behavior where
  overlap : Overlap
  special : Bool
  deriving DecidableEq, Repr

def overlap (p : Rank) :=
  if p .hiss ≤ p .dental then
    if p .cluster ≤ p .dental then
      if p .cluster ≤ p .hiss then Overlap.bothCluster else .bothHiss
    else .hiss
  else if p .cluster ≤ p .dental then .cluster else .neither

def behavior (p : Rank) : Behavior :=
  ⟨overlap p,decide (p .breath ≤ p .dental)⟩

def ordinary : Bid := (.dental,[.dental])
def protect : Bid := (.cluster,[.keep])
def optional : Bid := (.hiss,[.keep,.dental])

def atCluster : Overlap → Bid
  | .neither | .hiss => ordinary
  | _ => protect

def atHiss : Overlap → Bid
  | .neither | .cluster => ordinary
  | _ => optional

def atBoth : Overlap → Bid
  | .neither => ordinary
  | .cluster | .bothCluster => protect
  | .hiss | .bothHiss => optional

def forecast (s : Behavior) (c : Class) (q : Bool) : Bid :=
  match c with
  | .other => (.dental,[])
  | .hiss => if q then atBoth s.overlap else atHiss s.overlap
  | .ordinary => if q then atCluster s.overlap else ordinary
  | .back => if q then atCluster s.overlap else
      if s.special then (.breath,[.keep,.back]) else ordinary
  | .lip => if q then atCluster s.overlap else
      if s.special then (.breath,[.keep,.lip]) else ordinary

theorem resolved (p : Rank) (i : Window) :
    resolve p i = forecast (behavior p) i.cls i.cluster := by
  simp only [resolve,computed]
  cases i.cls <;> cases i.cluster <;> simp [forecast,rows,prefer,behavior,ordinary]
  all_goals
    by_cases h : p .hiss ≤ p .dental <;>
    by_cases c : p .cluster ≤ p .dental <;>
    by_cases t : p .cluster ≤ p .hiss <;>
    simp [overlap,h,c,t,atHiss,atCluster,atBoth,ordinary,protect,optional] <;> omega

end Panini.Whole.Khar
