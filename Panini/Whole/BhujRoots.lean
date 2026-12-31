import Panini.Whole.NityaDuration

/-!
# The three entries of the prior-action examples

https://thevyasa.in/dhatupatha/ 7.17, 1.1074 and 1.286.
The bhuj of eating and the pā of drinking have a single low vowel
after removing markers. Preserve the lexical accent even though the
surface printer drops tone. The separate protection reading is absent.
The note after 7.17 classifies the root as anudātta and the
marker as udātta. The latter does not itself license middle voice.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Derivation
open B008 (Phone oral)
open ItMarkers (Lexeme)
open Nitya (pa ja)

inductive Act where
  | eat | drink
  deriving Repr, DecidableEq, BEq

def bha : Phone := .c (.stop .labial .voicedAsp)
def low (v : B008.Vowel) : Phone := .v v .anudatta false
def host : Act → List Phone
  | .eat => [bha,low .u,ja]
  | .drink => [pa,low .aa]

def note : Phone := .v .a .udatta true
def entry : Act → Lexeme
  | .eat => ⟨"bhuj",host .eat ++ [note]⟩
  | .drink => ⟨"pā",host .drink⟩

def log (a : Act) := Markers.parse .root (entry a).citation
def heard (a : Act) := Markers.spell (Markers.audible (log a))

structure Book where
  rudhadi : List Lexeme
  bhvadi : List Lexeme

def row (b : Book) : Act → List Lexeme
  | .eat => b.rudhadi
  | .drink => b.bhvadi

def listed (xs : List Lexeme) (e : Lexeme) :=
  ItMarkers.root ⟨[xs],e,.action⟩

theorem root (xs : List Lexeme) (e : Lexeme) : listed xs e = true ↔ e ∈ xs := by
  rw [listed,ItMarkers.exactRoot.iff_spec]
  simp [ItMarkers.rootSpec]
  constructor
  · rintro ⟨⟨s,l⟩,m,h,r⟩
    cases h
    cases r
    exact m
  · exact fun h => ⟨_,h,rfl,rfl⟩

open ItMarkers in
def Parsed (a : Act) :=
  (a = .eat → nasalSpec {domain := .root,text := (entry a).citation,pos := 3,span := [note]}) ∧
  Markers.source (log a) = (entry a).citation ∧
  (a = .eat → deletionSpec ⟨(host a).map Block.sound ++ [.it note []],
    Markers.audible (log a)⟩) ∧ Markers.audible (log a) = host a ∧
  heard a = (entry a).entry

theorem parsed (a : Act) : Parsed a := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact (ItMarkers.exactNasal.iff_spec _).mp rfl
  · cases a <;> rfl
  · rintro rfl
    exact (ItMarkers.exactDeletion.iff_spec _).mp rfl
  all_goals cases a <;> rfl

def goStem : List Phone := [.c .v,.c .r,.v .a .udatta false,ja]
def goNote : Phone := .v .a .udatta true
def vraj : Lexeme := ⟨"vraj",goStem ++ [goNote]⟩
def goLog := Markers.parse .root vraj.citation
def motion := Markers.spell (Markers.audible goLog)

open ItMarkers in
def Moving :=
  nasalSpec {domain := .root,text := vraj.citation,pos := 4,span := [goNote]} ∧
  deletionSpec ⟨goStem.map Block.sound ++ [.it goNote []],Markers.audible goLog⟩ ∧
  Markers.source goLog = vraj.citation ∧ Markers.audible goLog = goStem ∧
  goLog.any Markers.byBenefit = false ∧ motion = "vraj"

theorem moving : Moving :=
  ⟨(ItMarkers.exactNasal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,
    rfl,rfl,rfl,rfl⟩

theorem marker_accent :
    (entry .eat).citation = [bha,.v .u .anudatta false,ja,.v .a .udatta true] ∧
    (log .eat).any Markers.byBenefit = false ∧ heard .eat = "bhuj" :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.Bhuj
