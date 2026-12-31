import Panini.Whole.Pass
import Panini.Derivation.CharacterNouns
import Panini.Derivation.AgentNoun
import Panini.Derivation.Markers
import Panini.Certified.Habitual
import Panini.Certified.LexicalChanges
import Panini.Certified.AugmentBans
import Panini.Certified.RootFormation
import Panini.Certified.AccentBases

/-!
# One sṛ, two marker histories and two accent sites

Bare ordinary present agents with a disposition, practice or excellence
predicated of this action. We query just kmarac and kvarap, including
the nipātana of gatvara. The key iṇ is distinct from iṅ. Ghas is taken
as the independent entry in Habitual. The input contains neither a
suffix nor an accent. Both analyses of sṛ are retained in this query.

CharacterNouns and AgentNoun already compute unaccented forms separately.
Here their citations and prepared radicals enter one search. The lost
final consonant determines both whether to test positive for tuk and
which accent survives. Even after naś, where there is no t, pit prevents
suffix-initial udātta. The c-it prescription takes the whole domain.
We compute the independent accent tier before inflection or dependent
svarita. It is a prediction of the stated competition, without a claim
of separate accent attestation for each example. No ranking against
other kṛts, prefixes, other root readings, gender or case formation.

Kāśikā on 3.2.134,160,163–164 lists both sets, explains p and the
gam loss, and refers to the iṭ prohibition. For accent compare 3.1.3–4
and 6.1.162–163. The latter illustrates a c-marked kṛt with ghurac.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/
namespace Panini.Whole.FamiliarKrt
open Batch Certified Derivation
open B132 (Pattern acute)

inductive Root where
  | sr | ghas | ad | iN | nash | ji | gam | iNg
  deriving DecidableEq, Repr

inductive Affix where
  | kmarac | kvarap
  deriving DecidableEq, Repr

structure Request where
  root : Root
  role : Habitual.Role := .agent
  present : Bool := true
  readings : List Habitual.Reading

def key : Root → String
  | .sr => "sṛ" | .ghas => "ghas" | .ad => "ad" | .iN => "iṇ"
  | .nash => "naś" | .ji => "ji" | .gam => "gam" | .iNg => "iṅ"

def Context (x : Request) : Prop :=
  x.role = .agent ∧ x.present = true ∧
  (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def Selects (r : Root) : Affix → Prop
  | .kmarac => r = .sr ∨ r = .ghas ∨ r = .ad
  | .kvarap => r = .iN ∨ r = .nash ∨ r = .ji ∨ r = .sr ∨ r = .gam

def Domain (x : Request) := Context x ∧ x.root ≠ .iNg

def citation : Affix → List B008.Phone
  | .kmarac => CharacterNouns.taught .kmarac
  | .kvarap => AgentNoun.taught .kvarap

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def name (a : Affix) := Markers.spell (citation a)
def marks (a : Affix) := (Markers.spell (Markers.deleted (log a))).toList
def residue (a : Affix) := Markers.spell (Markers.audible (log a))

def tones (a : Affix) := if a = .kmarac then acute 2 0 else acute 0 2
def ending (a : Affix) := if a = .kmarac then "mara" else "vara"

theorem audit (a : Affix) :
    Markers.source (log a) = citation a ∧
    marks a = (if a = .kmarac then ['k','c'] else ['k','p']) ∧
    residue a = ending a := by
  refine ⟨(Markers.accounting ..).1,?_⟩
  cases a <;> exact ⟨rfl,rfl⟩

/-! Check ordinary attachment and the adjusted gam proposal against
the *same* root and action. Only the latter passes a clipped radical. -/

def proposal (x : Request) (a : Affix) (clip : Bool) : Habitual.Query :=
  let s := Habitual.Stem.root (key x.root)
  let part := if clip then Habitual.Part.adjusted s (AgentNoun.prepare .gam) else .base s
  { stem := s, present := x.present, role := x.role, readings := x.readings,
    result := .give [part,.krt (name a)] }

def grant (x : Request) : Affix → Bool
  | .kmarac => Habitual.listed (proposal x .kmarac false)
      [.root "sṛ",.root "ghas",.root "ad"] "kmarac"
  | .kvarap => Habitual.listed (proposal x .kvarap false) Habitual.kvarapSet "kvarap" ||
      Habitual.gatvara (proposal x .kvarap true)

def enabled (x : Request) (a : Affix) := x.role == .agent && grant x a

section
open Habitual

private theorem ordinary (x : Request) (a : Affix) :
    Licensed (proposal x a false) (name a) ↔
      x.present = true ∧ Relevant (proposal x a false) :=
  and_congr_right fun _ => and_iff_left ((takes_iff ..).mp rfl)

private theorem adjusted (x : Request) :
    Changed (proposal x .kvarap true) "ga" "kvarap" ↔
      x.present = true ∧ Relevant (proposal x .kvarap true) :=
  and_congr_right fun _ => and_iff_left ⟨_,rfl,(formation_iff ..).mpr rfl⟩

theorem enabled_iff (x : Request) (a : Affix) :
    enabled x a = true ↔ Context x ∧ Selects x.root a := by
  rw [enabled,Bool.and_eq_true,beq_iff_eq,Context,and_assoc]
  apply and_congr_right
  intro role
  cases a with
  | kmarac =>
    rw [grant,exactKmarac.iff_spec]
    have aux := ordinary x .kmarac
    rw [show name .kmarac = "kmarac" from rfl] at aux
    rw [aux,and_comm]
    simp only [Relevant,Typical,proposal,role,true_or,true_and]
    apply and_congr_right
    intro _
    cases x.root <;> simp [Selects,key]
  | kvarap =>
    rw [grant,Bool.or_eq_true,exactKvarap.iff_spec,exactGatvara.iff_spec]
    have aux := ordinary x .kvarap
    rw [show name .kvarap = "kvarap" from rfl] at aux
    rw [aux,adjusted]
    simp only [Relevant,Typical,proposal,role,true_or,true_and,← or_and_right]
    rw [and_comm]
    apply and_congr_right
    intro _
    cases x.root <;> simp [Selects,key]
end

/-! The input to the shortness test uses SLP1. Use the prior
preparations and retain both analyses of sṛ. -/

def radical : Root → Affix → String
  | .sr,.kmarac => String.mk (CharacterNouns.graded .sr)
  | .ghas,_ => String.mk (CharacterNouns.graded .ghas)
  | .ad,_ => String.mk (CharacterNouns.graded .ad)
  | .sr,.kvarap => AgentNoun.prepare .sr
  | .iN,_ => AgentNoun.prepare .i
  | .nash,_ => AgentNoun.prepare .nash
  | .ji,_ => AgentNoun.prepare .ji
  | .gam,_ => AgentNoun.prepare .gam
  | .iNg,_ => "i"

def host : Root → String
  | .gam => "ga" | .iN | .iNg => "i" | r => key r

def letters (r : Root) (a : Affix) : B126.Form :=
  ((Grammar.Phonemes.readSLP? (radical r a)).getD []).map Grammar.Phonemes.to126

def sound? : B008.Phone → Option Panini.Sound
  | .c (.stop .labial .nasal) => some .m
  | p => AgentNoun.translate? p

def parsed (a : Affix) : B126.Affix :=
  ⟨.krt,(Markers.deleted (log a)).filterMap sound?,
    ((Markers.audible (log a)).filterMap sound?).map B126.Phone.p⟩

def site (r : Root) (a : Affix) : LexicalChanges.TukSite :=
  let pre := (letters r a).dropLast
  let last := (letters r a).getLast?.getD (.p .m)
  ⟨pre,last,.internal,true,parsed a,pre ++ [last,.p .t]⟩

def Short (r : Root) := r = .iN ∨ r = .ji ∨ r = .sr ∨ r = .gam ∨ r = .iNg

theorem alignment (r : Root) (a : Affix) :
    letters r a = (site r a).front ++ [(site r a).last] ∧
    AgentNoun.spell (letters r a) = host r ∧
    AgentNoun.spell (parsed a).body = residue a := by
  cases r <;> cases a <;> exact ⟨rfl,rfl,rfl⟩

def dental (r : Root) (a : Affix) := LexicalChanges.krtT (site r a)

theorem dental_iff (r : Root) (a : Affix) :
    dental r a = true ↔ a = .kvarap ∧ Short r := by
  have edge : (site r a).last.short = true ↔ Short r := by
    cases r <;> cases a <;> unfold Short <;> decide +kernel
  have p : Sound.p ∈ (parsed a).markers ↔ a = .kvarap := by
    cases a <;> decide
  have last : LexicalChanges.internalLast (site r a) = (site r a).last := rfl
  have follow : (site r a).following = parsed a := rfl
  rw [dental,LexicalChanges.exactKrtT.iff_spec,LexicalChanges.Tuk,last,follow,edge,p]
  simp only [site,parsed,true_and,and_true,and_comm]

def banSite (r : Root) (a : Affix) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex (key r), host := AgentNoun.spell (letters r a),
     affix := .krt (name a), suffix := residue a}

def bare (r : Root) (a : Affix) := AugmentBans.run AugmentBans.vas (banSite r a)

theorem no_it (r : Root) (a : Affix) : bare r a = true := by
  rw [bare,AugmentBans.exactVas.iff_spec]
  refine ⟨⟨name a,.inl rfl⟩,?_,⟨rfl,rfl,rfl⟩⟩
  cases a
  · exact ⟨'m',"ara".toList,rfl,by decide⟩
  · exact ⟨'v',"ara".toList,rfl,by decide⟩

/-! The p test uses the audible ending with its lost markers. The
root and c tests see the entire live boundary, including any tuk. -/

def suffixPitch (a : Affix) : RootFormation.Accent :=
  ⟨(residue a).toList.map fun c =>
    if B132.isVowel c then B032.Sound.vowel c else .consonant c,
   false,(marks a).contains 'p'⟩

def lowered (a : Affix) :=
  let s := suffixPitch a
  RootFormation.run RootFormation.lower ⟨s,B032.markFirst .anudatta s.sounds⟩

theorem lowered_iff (a : Affix) : lowered a = true ↔ a = .kvarap := by
  unfold lowered
  rw [RootFormation.exactLow.iff_spec,RootFormation.lowReading,← RootFormation.mark_iff]
  cases a <;> decide

def contact (r : Root) (a : Affix) (t : Bool) : AccentBases.Form :=
  {base := radical r a ++ if t then "t" else "", ending := residue a,
   markers := marks a, root := true, meaning := .agent}

def pitch (f : AccentBases.Form) (a : Affix) : Pattern :=
  let last := acute (AccentBases.size f - 1) 0
  let root := acute (B132.nuclei f.base - 1) (B132.nuclei f.ending)
  if AccentBases.cit ⟨f,last⟩ then last
  else if lowered a && AccentBases.rootMark ⟨f,root⟩ then root else []

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | pitch_eq | Lowering on the pit branch permits the root accent while cit takes the last vowel of the complex.
theorem pitch_eq (r : Root) (a : Affix) (t : Bool) :
    pitch (contact r a t) a = tones a := by
  let f := contact r a t
  have l : B132.nuclei f.base = 1 := by
    unfold f
    cases r <;> cases a <;> cases t <;> rfl
  have u : B132.nuclei f.ending = 2 := by
    unfold f
    cases a <;> rfl
  have n : AccentBases.size f = 3 := by rw [AccentBases.size,l,u]
  have c : 'c' ∈ f.markers ↔ a = .kmarac := by
    change 'c' ∈ marks a ↔ _
    cases a <;> decide
  have valid : f.root = true := rfl
  have live : f.elided = false := rfl
  change pitch f a = _
  simp only [pitch,n,l,u,AccentBases.exactCit.iff_spec,AccentBases.Cit,c,live,
    AccentBases.Ult,AccentBases.Peak,Bool.and_eq_true,lowered_iff,
    AccentBases.exactRoot.iff_spec,AccentBases.RootMark,valid,AccentBases.BeforeSuffix]
  cases a <;> decide

structure Word where
  text : String
  tier : Pattern
  deriving DecidableEq, Repr

abbrev Trace := Affix × Bool

def pronounce (r : Root) (a : Affix) : Trace × Word :=
  let t := dental r a
  let left := AgentNoun.spell (letters r a) ++ if t then "t" else ""
  ((a,t),⟨left ++ residue a,pitch (contact r a t) a⟩)

def choices (x : Request) :=
  [Affix.kmarac,.kvarap].filter fun a => enabled x a && bare x.root a

def run (x : Request) := (choices x).map (pronounce x.root)

def Derives (x : Request) (h : Trace) (w : Word) : Prop :=
  Context x ∧ Selects x.root h.1 ∧
  (h.2 = true ↔ h.1 = .kvarap ∧ Short x.root) ∧
  w.text = host x.root ++ (if h.2 then "t" else "") ++ ending h.1 ∧
  w.tier = tones h.1

theorem choices_iff (x : Request) (a : Affix) :
    a ∈ choices x ↔ Context x ∧ Selects x.root a := by
  have mem : a ∈ [Affix.kmarac,.kvarap] := by cases a <;> simp
  simp only [choices,List.mem_filter,mem,true_and,Bool.and_eq_true,no_it,and_true,enabled_iff]

private theorem log_iff (r : Root) (a : Affix) (t : Bool) (w : Word) :
    pronounce r a = ((a,t),w) ↔
      (t = true ↔ a = .kvarap ∧ Short r) ∧
      w.text = host r ++ (if t then "t" else "") ++ ending a ∧ w.tier = tones a := by
  rcases w with ⟨s,p⟩
  simp only [pronounce,(alignment r a).2.1,(audit a).2.2,pitch_eq,
    Prod.mk.injEq,Word.mk.injEq,true_and,← dental_iff]
  cases dental r a <;> cases t <;> simp [eq_comm]

-- connects: Panini.Certified.Habitual | Panini.Certified.LexicalChanges | run_iff | The two choices at sṛ and the clipped gam leave different short-vowel sites for the p marker.
-- connects: Panini.Certified.Habitual | Panini.Certified.AccentBases | run_iff | The same selected affix that supplies the surviving exponent chooses whole-domain or radical udātta.
theorem run_iff (x : Request) (h : Trace) (w : Word) :
    (h,w) ∈ run x ↔ Derives x h w := by
  rcases h with ⟨a,t⟩
  simp only [run,List.mem_map,choices_iff,Derives]
  constructor
  · rintro ⟨b,⟨hx,hb⟩,e⟩
    have k : b = a := congrArg (fun z : Trace × Word => z.1.1) e
    subst b
    exact ⟨hx,hb,(log_iff ..).mp e⟩
  · rintro ⟨hx,ha,d⟩
    exact ⟨a,⟨hx,ha⟩,(log_iff ..).mpr d⟩

private theorem covered (r : Root) : r ≠ .iNg ↔ ∃ a, Selects r a := by
  have split : (∃ a, Selects r a) ↔ Selects r .kmarac ∨ Selects r .kvarap := by
    constructor
    · rintro ⟨a,h⟩
      cases a
      · exact .inl h
      · exact .inr h
    · exact fun h => h.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩)
  rw [split]
  cases r <;> simp [Selects]

theorem progress (x : Request) : Domain x ↔ ∃ h w, Derives x h w := by
  rw [Domain,covered]
  constructor
  · rintro ⟨hx,a,ha⟩
    exact ⟨(pronounce x.root a).1,(pronounce x.root a).2,(run_iff ..).mp
      (List.mem_map.mpr ⟨a,(choices_iff ..).mpr ⟨hx,ha⟩,rfl⟩)⟩
  · rintro ⟨h,_,hx,ha,_⟩
    exact ⟨hx,h.1,ha⟩

def grammar : Pass Request Trace Word := ⟨Domain,Derives,run,run_iff,progress⟩

/-- Two trials, structural scans on the readings and fixed finite
citations, then one realization per surviving trial. -/
theorem bound (x : Request) : (run x).length ≤ 2 := by
  rw [run,List.length_map]
  exact List.length_filter_le ..

theorem two_iff (x : Request) :
    (run x).length = 2 ↔ Context x ∧ x.root = .sr := by
  rw [run,List.length_map]
  have pair : (choices x).length = 2 ↔
      Affix.kmarac ∈ choices x ∧ Affix.kvarap ∈ choices x := by
    simp only [choices,no_it,Bool.and_true]
    cases u : enabled x .kmarac <;> cases v : enabled x .kvarap <;> simp [u,v]
  rw [pair,choices_iff,choices_iff]
  cases x.root <;> simp [Selects]

/-- The independent contour alone recovers the history on every
output, even though absence of t could come from either family. -/
theorem recover {x : Request} {h : Trace} {w : Word} (hw : (h,w) ∈ run x) :
    (w.tier = acute 2 0 ↔ h.1 = .kmarac) ∧
    (h.2 = true ↔ w.tier = acute 0 2 ∧ x.root ≠ .nash) := by
  obtain ⟨_,lex,t,_,tier⟩ := (run_iff ..).mp hw
  rw [tier,t]
  cases k : h.1 <;> rw [k] at lex
  · simp [tones,show acute 2 0 ≠ acute 0 2 from B132.different_sites (by decide)]
  · cases q : x.root <;> rw [q] at lex <;> simp [Selects] at lex <;> unfold Short <;> decide

def sample (r : Root) : Request := {root := r, readings := [.custom]}

theorem contrasts :
    grammar.outputs (sample .sr) =
      [⟨"sṛmara",acute 2 0⟩,⟨"sṛtvara",acute 0 2⟩] ∧
    grammar.outputs (sample .ghas) = [⟨"ghasmara",acute 2 0⟩] ∧
    grammar.outputs (sample .ad) = [⟨"admara",acute 2 0⟩] ∧
    grammar.outputs (sample .iN) = [⟨"itvara",acute 0 2⟩] ∧
    grammar.outputs (sample .ji) = [⟨"jitvara",acute 0 2⟩] ∧
    grammar.outputs (sample .nash) = [⟨"naśvara",acute 0 2⟩] ∧
    grammar.outputs (sample .gam) = [⟨"gatvara",acute 0 2⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejects :
    run (sample .iNg) = [] ∧
    run {(sample .sr) with role := .object} = [] ∧
    run {(sample .sr) with present := false} = [] ∧
    run {(sample .sr) with readings := [.ability]} = [] ∧
    (⟨"sṛmara",acute 0 2⟩ : Word) ∉ grammar.outputs (sample .sr) ∧
    (⟨"sṛvara",acute 0 2⟩ : Word) ∉ grammar.outputs (sample .sr) ∧
    (⟨"naśtvara",acute 0 2⟩ : Word) ∉ grammar.outputs (sample .nash) ∧
    (⟨"gamvara",acute 0 2⟩ : Word) ∉ grammar.outputs (sample .gam) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rw [contrasts.1,contrasts.2.2.2.2.2.1,contrasts.2.2.2.2.2.2]
  decide

end Panini.Whole.FamiliarKrt
