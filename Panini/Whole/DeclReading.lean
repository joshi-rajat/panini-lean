import Panini.Whole.DeclContact
import Panini.Whole.DeclFixed
import Panini.Whole.DeclAmbiguity
import Panini.Whole.DeclParse

/-!
# Inverting the contact derivation over every short-a stem

We give the reader only the printed result. There is no supply of stems
or of possible counts. A reading must be realizable by a proper adverb
request and a full pre-pause nominal derivation. We also compare the
language with the reader at pause when the headword is given.
-/
namespace Panini.Whole.DeclReading
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open DeclParse (Reading read)
open DrinkGrade (Cue)
open Nominal (BaseOf Numbered)

def request (r : Reading) (k : Nat) : Nominal.Request :=
  ⟨r.base ++ "a",r.gender,r.cas,k⟩

def Realizes (w : String) (r : Reading) :=
  ∃ a : FordAdverb.Request, a.cue = r.cue ∧ ∃ k,
    Numbered k r.num ∧ w ∈ DeclContact.run (request r k) a

theorem unique {b p : String} (h : BaseOf (b ++ "a") p) : p = b := by
  have j := h.1
  rw [String.data_append] at j
  exact String.ext (List.append_cancel_right j.symm)

-- connects: Panini.Whole.DeclContact | Panini.Whole.DeclParse | inverse | Recover every admissible gender and cell, without supplying a headword, adverb or population.
theorem inverse (w : String) (r : Reading) : r ∈ read w ↔ Realizes w r := by
  rw [DeclParse.exact]
  constructor
  · rintro ⟨hb,h⟩
    have k : Numbered (VowelClause.size r.num) r.num := by
      cases r.num <;> simp [Numbered,VowelClause.size]
    exact ⟨VowelScene.plain r.cue,rfl,_,k,
      (DeclContact.exact ..).mpr ⟨VowelScene.genuine _,_,_,hb,k,h⟩⟩
  · rintro ⟨a,e,k,hn,h⟩
    obtain ⟨_,p,m,hb,km,hf⟩ := (DeclContact.exact ..).mp h
    have b : p = r.base := unique hb
    have n : m = r.num := Construction.number_unique km hn
    subst p m
    rw [e] at hf
    exact ⟨hb,hf⟩

def language (r : Reading) :=
  DeclContact.run (request r (VowelClause.size r.num)) (VowelScene.plain r.cue)

theorem words (r : Reading) (hb : BaseOf (r.base ++ "a") r.base) :
    language r = DeclCode.forms r.base r.gender r.cas r.num r.cue := by
  have k : Numbered (VowelClause.size r.num) r.num := by
    cases r.num <;> simp [Numbered,VowelClause.size]
  exact DeclContact.outputs _ _ _ _ hb k (VowelScene.genuine _)

theorem indistinguishable {w : String} {r u : Reading} (h : Realizes w r) (j : Realizes w u) :
    language r = language u := by
  obtain ⟨hr,f⟩ := (DeclParse.exact ..).mp ((inverse ..).mpr h)
  obtain ⟨hu,g⟩ := (DeclParse.exact ..).mp ((inverse ..).mpr j)
  rw [words r hr,words u hu,DeclAmbiguity.forms_eq_iff]
  exact DeclAmbiguity.classify f g

theorem criterion {w : String} {r : Reading} (h : Realizes w r) (u : Reading) :
    Realizes w u ↔ BaseOf (u.base ++ "a") u.base ∧ r.cue = u.cue ∧
      DeclAmbiguity.Match r.base r.gender r.cas r.num u.base u.gender u.cas u.num := by
  have k := ((DeclParse.exact ..).mp ((inverse ..).mpr h)).2
  rw [← inverse,DeclParse.exact,DeclAmbiguity.alternative_iff k]

-- connects: Panini.Whole.DeclContact | Panini.Whole.DeclFixed | fixed | Replacing pause with the adverb removes exactly the readings with another grammatical number for a known headword and gender.
theorem fixed {w : String} {r : Reading} (h : Realizes w r) (d : Case) (n : Count) :
    Realizes w {r with cas := d, num := n} ↔
      (d,n) ∈ Paradigm.readings r.gender r.cas r.num ∧ r.num = n := by
  obtain ⟨b,x⟩ := (DeclParse.exact ..).mp ((inverse ..).mpr h)
  rw [← inverse,DeclParse.exact,and_iff_right b]
  exact DeclFixed.equivalence x d n

theorem domain (b : String) (g : Gender) (q : Cue) (hb : BaseOf (b ++ "a") b) (w : String) :
    w ∈ DeclFixed.vocabulary b g q ↔ ∃ c n, Realizes w ⟨b,g,c,n,q⟩ := by
  simp only [DeclFixed.vocabulary_iff,← inverse,DeclParse.exact,hb,true_and]

def short : Reading := ⟨"dev",.masc,.dat,.pl,.place⟩
def long : Reading := ⟨"devebhy",.masc,.nom,.sg,.place⟩

theorem test :
    language short = ["devebhyotra"] ∧ language long = ["devebhyotra"] ∧
    language ⟨"dev",.masc,.nom,.pl,.place⟩ = ["devāyatra","devāatra"] ∧
    language ⟨"rām",.masc,.instr,.sg,.time⟩ = ["rāmeṇādhunā"] ∧
    language ⟨"phal",.neuter,.nom,.pl,.place⟩ = ["phalānyatra","phalāniatra"] ∧
    language ⟨"phal",.neuter,.loc,.pl,.place⟩ = ["phaleṣvatra","phaleṣuatra"] := by
  decide +kernel

end Panini.Whole.DeclReading
