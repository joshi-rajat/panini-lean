import Panini.Certified.CompoundSuffixes
import Panini.Whole.Pass

/-!
# Ordinary endings at a tatpuruṣa boundary

Here and below an input describes a formed node. A source proposes
an internal ending, optionally also allowing the bare node. We keep
the source in the history even when two proposals agree. This table
omits lexical stipulations and the later avyayībhāva section.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes

structure Input where
  f : Frame
  usage : RcUse := .other
  attitude : Emphasis := .other

inductive Ground where
  | five | hair | aperture | splendour | dark | blessing
  | secrecy | chest | road | digit | night | royal
  | cattle | leading | denomination | carpenter | surpass | likeDog
  | thigh | boat | halfBoat | measure | handful | hymn
  | localPriest | priest
  deriving DecidableEq, Repr

def grounds : List Ground :=
  [.five,.hair,.aperture,.splendour,.dark,.blessing,
   .secrecy,.chest,.road,.digit,.night,.royal,
   .cattle,.leading,.denomination,.carpenter,.surpass,.likeDog,
   .thigh,.boat,.halfBoat,.measure,.handful,.hymn,
   .localPriest,.priest]

theorem exhaustive (g : Ground) : g ∈ grounds := by cases g <;> decide
theorem unique : grounds.Nodup := by decide

def number : Ground → Nat
  | .five => 74
  | .hair => 75
  | .aperture => 76
  | .splendour => 78
  | .dark => 79
  | .blessing => 80
  | .secrecy => 81
  | .chest => 82
  | .road => 85
  | .digit => 86
  | .night => 87
  | .royal => 91
  | .cattle => 92
  | .leading => 93
  | .denomination => 94
  | .carpenter => 95
  | .surpass => 96
  | .likeDog => 97
  | .thigh => 98
  | .boat => 99
  | .halfBoat => 100
  | .measure => 101
  | .handful => 102
  | .hymn => 103
  | .localPriest => 104
  | .priest => 105

def affix : Ground → Suffix
  | .five => .a
  | .hair | .aperture | .splendour | .dark | .blessing | .secrecy | .chest
  | .road | .digit | .night => .ac
  | _ => .tac

def raw (i : Input) (r : Result) : Ground → Bool
  | .five => five ⟨i.f,r,i.usage⟩
  | .hair => run .ac false (pairTest ["prati","anu","ava"] ["sAman","loman"]) ⟨i.f,r⟩
  | .aperture => run .ac false aperture ⟨i.f,r⟩
  | .splendour => run .ac false (pairTest ["brahman","hastin"] ["varcas"]) ⟨i.f,r⟩
  | .dark => run .ac false (pairTest ["ava","sam","anDa"] ["tamas"]) ⟨i.f,r⟩
  | .blessing => run .ac false blessingTest ⟨i.f,r⟩
  | .secrecy => run .ac false (pairTest ["anu","ava","tapta"] ["rahas"]) ⟨i.f,r⟩
  | .chest => run .ac false chestTest ⟨i.f,r⟩
  | .road => road ⟨i.f,r⟩
  | .digit => run .ac false digit ⟨i.f,r⟩
  | .night => run .ac false night ⟨i.f,r⟩
  | .royal => run .tac false royal ⟨i.f,r⟩
  | .cattle => run .tac false cattle ⟨i.f,r⟩
  | .leading => run .tac false leading ⟨i.f,r⟩
  | .denomination => run .tac false denomination ⟨i.f,r⟩
  | .carpenter => run .tac false (tatPair ["grAma","kOwa"] "takzan") ⟨i.f,r⟩
  | .surpass => run .tac false (tatPair ["ati"] "Svan") ⟨i.f,r⟩
  | .likeDog => run .tac false likeDog ⟨i.f,r⟩
  | .thigh => run .tac false thigh ⟨i.f,r⟩
  | .boat => run .tac false boat ⟨i.f,r⟩
  | .halfBoat => run .tac false (tatPair ["arDa"] "nO") ⟨i.f,r⟩
  | .measure => run .tac true measure ⟨i.f,r⟩
  | .handful => run .tac true handful ⟨i.f,r⟩
  | .hymn => run .tac true hymn ⟨i.f,r⟩
  | .localPriest => run .tac false localPriest ⟨i.f,r⟩
  | .priest => run .tac true priest ⟨i.f,r⟩

def Grants (i : Input) (r : Result) : Ground → Prop
  | .five => fiveSpec ⟨i.f,r,i.usage⟩
  | .hair => hair ⟨i.f,r⟩
  | .aperture => apertureSpec ⟨i.f,r⟩
  | .splendour => splendour ⟨i.f,r⟩
  | .dark => dark ⟨i.f,r⟩
  | .blessing => blessingSpec ⟨i.f,r⟩
  | .secrecy => secrecy ⟨i.f,r⟩
  | .chest => chestSpec ⟨i.f,r⟩
  | .road => roadSpec ⟨i.f,r⟩
  | .digit => digitSpec ⟨i.f,r⟩
  | .night => nightSpec ⟨i.f,r⟩
  | .royal => royalSpec ⟨i.f,r⟩
  | .cattle => cattleSpec ⟨i.f,r⟩
  | .leading => leadingSpec ⟨i.f,r⟩
  | .denomination => denominationSpec ⟨i.f,r⟩
  | .carpenter => carpenter ⟨i.f,r⟩
  | .surpass => surpass ⟨i.f,r⟩
  | .likeDog => likeDogSpec ⟨i.f,r⟩
  | .thigh => thighSpec ⟨i.f,r⟩
  | .boat => boatSpec ⟨i.f,r⟩
  | .halfBoat => halfBoat ⟨i.f,r⟩
  | .measure => measureSpec ⟨i.f,r⟩
  | .handful => handfulSpec ⟨i.f,r⟩
  | .hymn => hymnSpec ⟨i.f,r⟩
  | .localPriest => localPriestSpec ⟨i.f,r⟩
  | .priest => priestSpec ⟨i.f,r⟩

theorem source (i : Input) (r : Result) (g : Ground) :
    raw i r g = true ↔ Grants i r g := by
  cases g with
  | five => exact exactFive.iff_spec ⟨i.f,r,i.usage⟩
  | hair => exact exactHair.iff_spec ⟨i.f,r⟩
  | aperture => exact exactAperture.iff_spec ⟨i.f,r⟩
  | splendour => exact exactSplendour.iff_spec ⟨i.f,r⟩
  | dark => exact exactDark.iff_spec ⟨i.f,r⟩
  | blessing => exact exactBlessing.iff_spec ⟨i.f,r⟩
  | secrecy => exact exactSecrecy.iff_spec ⟨i.f,r⟩
  | chest => exact exactChest.iff_spec ⟨i.f,r⟩
  | road => exact exactRoad.iff_spec ⟨i.f,r⟩
  | digit => exact exactDigit.iff_spec ⟨i.f,r⟩
  | night => exact exactNight.iff_spec ⟨i.f,r⟩
  | royal => exact exactRoyal.iff_spec ⟨i.f,r⟩
  | cattle => exact exactCattle.iff_spec ⟨i.f,r⟩
  | leading => exact exactLeading.iff_spec ⟨i.f,r⟩
  | denomination => exact exactDenomination.iff_spec ⟨i.f,r⟩
  | carpenter => exact exactCarpenter.iff_spec ⟨i.f,r⟩
  | surpass => exact exactSurpass.iff_spec ⟨i.f,r⟩
  | likeDog => exact exactLikeDog.iff_spec ⟨i.f,r⟩
  | thigh => exact exactThigh.iff_spec ⟨i.f,r⟩
  | boat => exact exactBoat.iff_spec ⟨i.f,r⟩
  | halfBoat => exact exactHalfBoat.iff_spec ⟨i.f,r⟩
  | measure => exact exactMeasure.iff_spec ⟨i.f,r⟩
  | handful => exact exactHandful.iff_spec ⟨i.f,r⟩
  | hymn => exact exactHymn.iff_spec ⟨i.f,r⟩
  | localPriest => exact exactLocalPriest.iff_spec ⟨i.f,r⟩
  | priest => exact exactPriest.iff_spec ⟨i.f,r⟩


def optional : Ground → Bool
  | .measure | .handful | .hymn | .priest => true
  | _ => false

theorem suffix_form (f : Frame) (s : Suffix) (b : Bool) (p : Frame → Bool)
    (r : Result) :
    run s b p ⟨f,r⟩ = true ↔ run s b p ⟨f,attach f s⟩ = true ∧
      (r = attach f s ∨ b = true ∧ r = bare f) := by
  cases h : p f <;> cases b <;> simp [run,generate,h]

def active (i : Input) (g : Ground) := raw i (attach i.f (affix g)) g

theorem shape (i : Input) (g : Ground) (r : Result) :
    Grants i r g ↔ active i g = true ∧
      (r = attach i.f (affix g) ∨ optional g = true ∧ r = bare i.f) := by
  rw [← source,active]
  cases g <;> unfold raw <;> first | apply suffix_form | simp [affix,optional,five,road,recited]

def Applicable (i : Input) (g : Ground) := ∃ r, Grants i r g

theorem exists_iff (i : Input) (g : Ground) :
    active i g = true ↔ Applicable i g := by
  constructor
  · intro a
    exact ⟨_,(source ..).mp a⟩
  · rintro ⟨r,v⟩
    exact ((shape ..).mp v).1

theorem interval (g : Ground) : 68 < number g ∧ number g < 113 := by
  cases g <;> decide

end Panini.Whole.Samasanta
