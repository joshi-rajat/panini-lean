import Panini.Grammar.Phonemes
import Panini.Certified.Quantity
import Panini.Certified.Bases
import Panini.Certified.ConsonantChoice

/-!
# Quantities and weights for the alternative sites of 8.2.86

Each site carries the entire remaining phone sequence. Intervening
consonants are counted up to the next vowel. A single aspirated stop
is one phone irrespective of the number of letters in its IAST token.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def vowel : B127.V → Vocalic
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
  | .r => .r | .rr => .rr | .l => .l | .ai => .ai | .au => .au | .e => .e | .o => .o

def quantity : B127.V → B006.Quantity
  | .a | .i | .u | .r | .l => .hrasva
  | _ => .dirgha

def Long (v : Vocalic) := v ∈ [.aa,.ii,.uu,.rr,.e,.o,.ai,.au]

def duration (v : B127.V) := B006.matras (quantity v)

def measured (v : B127.V) (q : B006.Quantity) :=
  Quantity.measure ⟨[(ofVowel v).base],2 * duration v,q⟩

theorem measure (v : B127.V) (q : B006.Quantity) :
    measured v q = true ↔ q = quantity v := by
  rw [measured,Quantity.exactMeasure.iff_spec,Quantity.measured]
  have a : Quantity.single [(ofVowel v).base] :=
    ⟨_,rfl,by unfold Quantity.vowel; cases v <;> decide⟩
  rw [and_iff_right a]
  cases q <;> cases v <;> decide

structure Site where
  nucleus : B127.V
  following : Stem

def gap : Stem → Nat
  | [] => 0
  | p :: ps => if B163.vowel p then 0 else gap ps + 1

theorem cluster (ps : Stem) : Bases.cluster (ps.map Phone.base) ↔ 1 < gap ps := by
  have a (p : Phone) : p.base ∈ decode .h 14 ↔ ¬ B163.vowel p = true := by
    change _ ↔ ¬ Bases.vowel p.base = true
    simp [Bases.vowel_iff]
  match ps with
  | [] => simp [Bases.cluster,gap]
  | [_] => simp [Bases.cluster,gap]; split <;> simp
  | p :: r :: ps =>
    simp [Bases.cluster,a,gap,and_assoc]
    cases B163.vowel p <;> cases B163.vowel r <;> simp

def probe (x : Site) (w : B013.Weight) : Bases.Syllable :=
  ⟨(ofVowel x.nucleus).base,duration x.nucleus,x.following.map Phone.base,w⟩

def light (x : Site) :=
  measured x.nucleus .hrasva && Bases.lighter (probe x .laghu)

def heavy (x : Site) :=
  (measured x.nucleus .hrasva && Bases.heavyAtCluster (probe x .guru)) ||
  (measured x.nucleus .dirgha && Bases.heavyLong (probe x .guru))

def Heavy (x : Site) :=
  Long (vowel x.nucleus) ∨ 1 < gap x.following

theorem weights (x : Site) :
    (light x = true ↔ ¬ Heavy x) ∧ (heavy x = true ↔ Heavy x) := by
  have a : (ofVowel x.nucleus).base ∉ decode .h 14 :=
    (Bases.vowel_iff _).mp (by cases x.nucleus <;> decide)
  simp only [light,heavy,Bool.or_eq_true,Bool.and_eq_true,measure,Bases.exactLight.iff_spec,
    Bases.exactHeavyCluster.iff_spec,Bases.exactHeavyLong.iff_spec,Bases.lightSpec,
    Bases.clusterSpec,Bases.longSpec,Bases.short,probe,a,cluster,Heavy]
  cases x.nucleus <;> simp [vowel,quantity,duration,B006.matras,Long]


structure Beat where
  site : Site
  pitch : WordEndings.Tone

def note (x : Beat) : Nucleus :=
  ⟨vowel x.site.nucleus,x.pitch,false⟩

def line (xs : List Beat) := xs.map note

def eligible (x : Beat) (ys : List Beat) :=
  ys.isEmpty || (vowel x.site.nucleus != .r && vowel x.site.nucleus != .l &&
    heavy x.site && !light x.site)

def Place (x : Beat) (ys : List Beat) :=
  ys = [] ∨ vowel x.site.nucleus ≠ .r ∧ vowel x.site.nucleus ≠ .l ∧ Heavy x.site

def query (s : AddressSource) (before : Line) (x : Beat) (ys : List Beat) (o : Line) :
    Protraction := ⟨s,before,note x,gap x.site.following,line ys,o⟩

theorem eligible_iff (x : Beat) (ys : List Beat) : eligible x ys = true ↔ Place x ys := by
  simp only [eligible,Place,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,
    bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,(weights x.site).1,(weights x.site).2]
  simp [and_assoc]

theorem high_iff (s : AddressSource) (before : Line) (x : Beat) (ys : List Beat) (o : Line) :
    ConsonantChoice.HighPlace (query s before x ys o) ↔ Place x ys := by
  simp [ConsonantChoice.HighPlace,query,line,Place,Heavy,Long,note]

def raised (x : Beat) := prolong .high (note x)

theorem allowed (s : AddressSource) (before : Line) (x : Beat) (ys : List Beat) (o : Line) :
    ConsonantChoice.single (query s before x ys o) = true ↔
    ConsonantChoice.AddressSite s ∧ eligible x ys = true ∧
      (o = before ++ note x :: line ys ∨ o = before ++ raised x :: line ys) := by
  rw [ConsonantChoice.exactSingle.iff_spec,ConsonantChoice.SingleSpec,high_iff,eligible_iff]
  rfl

end Panini.Whole.Pluta
