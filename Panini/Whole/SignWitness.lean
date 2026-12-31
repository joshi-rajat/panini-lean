import Panini.Derivation.AffixSurvival
import Panini.Certified.UsageConditions
import Panini.Whole.EndingTone

/-!
# A Vedic śap reversal and the accent on the surviving root

Check the two *noncopying* juhotyādi witnesses of Kāśikā on 2.4.76,
after juhotyādibhyas tāvan na bhavati, before anyebhyaś ca bhavati.
The readings dāti priyāṇi and dhāti devam agree with AffixSurvival
on the two verbs. Use its luk analysis of the zero with no copy.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.76.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/

Third singular agentive active laṭ without preverb. Input readings
are isolated, unaccented tokens in SLP1, keyed by locus and analysis.
The caller supplies that analysis and the effective clause scope.
Only the Vedic branch is searched. The preceding study determines the
sign and ending. The independent text must witness that juxtaposition
at this locus. No inference of absence outside the supplied collection.

Kāśikā under 3.1.4 (pit exception), 6.1.162 (dhātoḥ, final vowel),
8.1.18 (ṛc and śloka pāda exclusions), 8.1.28 (nonfinite predecessor).
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.162.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.28.htm

Attested independent accent, RV 4.8.3c dā́ti priyā́ṇi (p. 7),
RV 7.90.3b dhiṣáṇā dhāti devám (p. 45). The second projection
takes the local clause, with no carried-over yad relation. Neither
the grammar nor the examples infer the clause boundaries from verse.
https://linguistics.berkeley.edu/gholland/rigveda/rvprt/RV04P.pdf#page=7
https://linguistics.berkeley.edu/gholland/rigveda/rvprt/RV07P.pdf#page=45

EndingTone's ordinary abhyasta pass excludes these Vedic inputs.
Reuse its general accent placement and sentence pass only. Output is
IAST with the independent accent tier before dependent svarita. No
recitation, external sandhi, other Vedic alternants, luṅ or sic.
-/

namespace Panini.Whole.SignWitness
open Batch Certified Derivation.AffixSurvival
open B132 (Pattern)
open B183 (Contour)

structure Input where
  root : Present
  locus : String
  texts : List (String × List Char)
  context : Tin.Context := {}

def Family (r : Present) := r = .da ∨ r = .dha

def Evidence (x : Input) :=
  (x.locus,x.root.base.toList ++ ['t','i']) ∈ x.texts

def Eligible (x : Input) := Family x.root ∧ Evidence x

def bare (r : Present) : Stage := ⟨.bare,r.base⟩

def links (r : Present) :=
  (stages (.present r true)).flatMap fun s =>
    if s.route = .bare then s.endings.map (s,·) else []

theorem links_eq (r : Present) :
    links r = if r = .da ∨ r = .dha then [(bare r,B175.ti)] else [] := by
  split
  · rename_i h
    have first : stages (.present r true) = [bare r] := by
      rcases h with rfl | rfl <;> rfl
    have last := (present_register r (bare r) (by rw [first]; exact List.mem_singleton_self _)).2
    rw [links,first,List.flatMap_singleton,if_pos (show (bare r).route = .bare from rfl),last]
    rfl
  · rename_i h
    have miss : Route.bare ∉ (stages (.present r true)).map Stage.route := by
      rw [selection]
      cases r <;> simp [predicted] at h ⊢
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro pair hp
    obtain ⟨s,hs,k⟩ := List.mem_flatMap.mp hp
    split at k
    · exact miss (List.mem_map.mpr ⟨s,hs,by assumption⟩)
    · exact List.not_mem_nil k

def group (r : Present) : UsageConditions.Class :=
  match B031.gana r.root with
  | .adadi => .adadi
  | .juhotyadi => .juhotyadi
  | .bhvadi => .other

def evidenceAt (x : Input) (s : Stage) (e : B175.Affix) : UsageConditions.Theme :=
  ⟨true,"śap",group x.root,s.base.toList,((copyText x.root.block).getD "").toList,
    ⟨x.locus,[],e.text,x.texts⟩,.luk⟩

-- connects: Panini.Derivation.AffixSurvival | Panini.Certified.UsageConditions | reversal_iff | The bare stage fixes both the absent copy and the ti against which the text must be compared.
theorem reversal_iff (x : Input) (h : Family x.root) :
    UsageConditions.Reversal .juhotyadi .slu (evidenceAt x (bare x.root) B175.ti) ↔
      Evidence x := by
  have g : group x.root = .juhotyadi := by
    rcases h with a | a <;> rw [a] <;> rfl
  have c : ((copyText x.root.block).getD "").toList = ['d','a'] := by
    rcases h with a | a <;> rw [a] <;> rfl
  rw [← UsageConditions.exactSlu.iff_spec]
  simp only [UsageConditions.reverseTheme,evidenceAt,g,c]
  change (true && UsageConditions.seen
    ⟨x.locus,[],['t','i'],x.texts⟩ x.root.base.toList) = true ↔ _
  simp [UsageConditions.seen,Evidence]

def suffix (e : B175.Affix) : RootFormation.Accent :=
  ⟨e.text.map (fun c => if B132.isVowel c then .vowel c else .consonant c),false,e.pit⟩

def mark (e : B175.Affix) := B032.markFirst .anudatta (suffix e).sounds

def form (s : Stage) (e : B175.Affix) : AccentBases.Form :=
  {base := s.base,ending := String.mk e.text,register := .mantra,root := true}

def permit (x : Input) (s : Stage) (e : B175.Affix) (p : Pattern) :=
  UsageConditions.reverseTheme .juhotyadi .slu (evidenceAt x s e) &&
  RootFormation.run RootFormation.lower ⟨suffix e,mark e⟩ &&
  AccentBases.rootMark ⟨form s e,p⟩

def Granted (x : Input) (s : Stage) (e : B175.Affix) (p : Pattern) :=
  UsageConditions.Reversal .juhotyadi .slu (evidenceAt x s e) ∧
  RootFormation.lowReading ⟨suffix e,mark e⟩ ∧
  AccentBases.RootMark ⟨form s e,p⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | permit_iff | The surviving ending must receive the pit low reading alongside the final root peak.
theorem permit_iff (x : Input) (s : Stage) (e : B175.Affix) (p : Pattern) :
    permit x s e p = true ↔ Granted x s e p := by
  simp only [permit,Granted,Bool.and_eq_true,UsageConditions.exactSlu.iff_spec,
    RootFormation.exactLow.iff_spec,AccentBases.exactRoot.iff_spec,and_assoc]

def high : Pattern := [.udatta,.low]

theorem place_iff (x : Input) (h : Family x.root) (p : Pattern) :
    Granted x (bare x.root) B175.ti p ↔ Evidence x ∧ p = high := by
  have low : RootFormation.lowReading ⟨suffix B175.ti,mark B175.ti⟩ :=
    (RootFormation.exactLow.iff_spec _).mp rfl
  have one : B132.nuclei (form (bare x.root) B175.ti).base = 1 := by
    rcases h with k | k <;> rw [k] <;> rfl
  rw [Granted,reversal_iff x h,and_iff_right low]
  apply and_congr_right
  intro _
  simp only [AccentBases.RootMark,AccentBases.BeforeSuffix,AccentBases.Peak,AccentBases.size,one]
  change (true = true ∧ 1 ≠ 0 ∧ 0 < 2 ∧ p = high) ↔ _
  simp

def target (x : Input) (s : Stage) (e : B175.Affix) (p : Pattern) : Tin.Input :=
  ⟨{key := iast (join s.base.toList e),kind := .tin,person := .third,number := .singular},
    p.map EndingTone.tone,{x.context with vedic := true}⟩

abbrev Trace := Stage × B175.Affix × Pattern

def prepare (x : Input) : List (Trace × Tin.Input) :=
  (links x.root).flatMap fun (s,e) =>
    let p := EndingTone.pre (form s e)
    if permit x s e p then [((s,e,p),target x s e p)] else []

def History (x : Input) (a : Trace) (t : Tin.Input) :=
  (a.1,a.2.1) ∈ links x.root ∧ Granted x a.1 a.2.1 a.2.2 ∧
    t = target x a.1 a.2.1 a.2.2

-- connects: Panini.Certified.AccentBases | Panini.Whole.EndingTone | prepare_iff | The peak of any licensed root reading must coincide with the computed placement before the actual ending.
theorem prepare_iff (x : Input) (a : Trace) (t : Tin.Input) :
    (a,t) ∈ prepare x ↔ History x a t := by
  rcases a with ⟨s,e,p⟩
  constructor
  · intro h
    obtain ⟨⟨r,f⟩,k,u⟩ := List.mem_flatMap.mp h
    dsimp only at u
    split at u
    · rename_i g
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ :=
        (show (s = r ∧ e = f ∧ p = EndingTone.pre (form r f)) ∧
          t = target x r f (EndingTone.pre (form r f)) from
          by simpa only [List.mem_singleton,Prod.mk.injEq] using u)
      exact ⟨k,(permit_iff ..).mp g,rfl⟩
    · exact (List.not_mem_nil u).elim
  · rintro ⟨k,g,rfl⟩
    have hp : p = EndingTone.pre (form s e) := EndingTone.strike_unique g.2.2.2.2
    apply List.mem_flatMap.mpr
    refine ⟨(s,e),k,?_⟩
    dsimp only
    rw [← hp,if_pos ((permit_iff ..).mpr g)]
    exact List.mem_singleton_self _

def path (x : Input) : Trace := (bare x.root,B175.ti,high)
def verb (x : Input) := target x (bare x.root) B175.ti high

theorem history_iff (x : Input) (a : Trace) (t : Tin.Input) :
    History x a t ↔ Eligible x ∧ a = path x ∧ t = verb x := by
  rcases a with ⟨s,e,p⟩
  by_cases h : Family x.root
  · simp only [History,links_eq,if_pos (show x.root = .da ∨ x.root = .dha from h),
      List.mem_singleton,Prod.mk.injEq,Eligible,h,true_and,path,verb]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,g,rfl⟩
      obtain ⟨k,rfl⟩ := (place_iff x h p).mp g
      exact ⟨k,⟨rfl,rfl,rfl⟩,rfl⟩
    · rintro ⟨k,⟨rfl,rfl,rfl⟩,rfl⟩
      exact ⟨⟨rfl,rfl⟩,(place_iff x h high).mpr ⟨k,rfl⟩,rfl⟩
  · simp [History,links_eq,if_neg (show ¬ (x.root = .da ∨ x.root = .dha) from h),Eligible,h]

def intrinsic : Pass Input Trace Tin.Input where
  accepts := Eligible
  allows := History
  run := prepare
  checked := prepare_iff
  progress := by
    intro x
    constructor
    · exact fun h => ⟨_,_,(history_iff ..).mpr ⟨h,rfl,rfl⟩⟩
    · rintro ⟨a,t,h⟩
      exact ((history_iff ..).mp h).1

theorem feeds : intrinsic.Feeds EndingTone.voiced := by
  intro x a t k
  obtain ⟨_,_,rfl⟩ := (history_iff ..).mp k
  exact ⟨rfl,rfl⟩

def grammar := intrinsic.chain EndingTone.voiced feeds

theorem progress (x : Input) : Eligible x ↔ grammar.run x ≠ [] := grammar.productive x

theorem continues {x a t} (h : (a,t) ∈ prepare x) :
    ∃ b out, ((a,t,b),out) ∈ grammar.run x :=
  intrinsic.continues EndingTone.voiced feeds h

def spelling (r : Present) := iast (r.base.toList ++ ['t','i'])

theorem key_eq (x : Input) (h : Family x.root) : (verb x).word.key = spelling x.root := by
  change iast (join x.root.base.toList B175.ti) = _
  rcases h with k | k <;> rw [k] <;> rfl

-- connects: Panini.Derivation.AffixSurvival | Panini.Whole.TinSentence | sound_complete | The Vedic stage supplies the root peak and actual word whose sentence reading is resolved after vocative visibility.
theorem sound_complete (x : Input) (w : String) (u : Contour) :
    (w,u) ∈ grammar.outputs x ↔ Eligible x ∧ w = spelling x.root ∧
      Tin.Reading x.context.analysis ⟨Tin.actual (verb x),(verb x).contour,u⟩ := by
  have k : u ∈ Tin.sentence.outputs (verb x) ↔
      Tin.Reading x.context.analysis ⟨Tin.actual (verb x),(verb x).contour,u⟩ :=
    Tin.surface _ ⟨rfl,rfl⟩ _
  rw [← k,Pass.realizes,Pass.realizes]
  constructor
  · rintro ⟨⟨a,t,b⟩,g,e,v⟩
    obtain ⟨h,_,rfl⟩ := (history_iff x a t).mp g
    exact ⟨h,e.trans (key_eq x h.1),b,v⟩
  · rintro ⟨h,e,b,v⟩
    exact ⟨(path x,verb x,b),(history_iff ..).mpr ⟨h,rfl,rfl⟩,
      e.trans (key_eq x h.1).symm,v⟩

/-- Recovery is against the entire earlier inventory, even after the
sentence operation has removed every independent high tone. -/
theorem recover {x : Input} {w : String} {u : Contour} (h : (w,u) ∈ grammar.outputs x) :
    analyze w = [.present x.root true] := by
  obtain ⟨⟨g,_⟩,rfl,_⟩ := (sound_complete ..).mp h
  have f : spelling x.root ∈ forms (.present x.root true) := by
    rw [spellings]
    rcases g with e | e <;> rw [e] <;> decide
  rw [inverse _ f]
  rcases g with e | e <;> rw [e] <;> decide

/-- A single site, a finite search of the supplied texts and at most
two sentence choices. All context operations are total list passes. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have limit (t : Tin.Input) : (EndingTone.voiced.run t).length ≤ 2 := by
    change ((Tin.generate t).map _).length ≤ 2
    rw [List.length_map]
    unfold Tin.generate
    split
    · rw [List.length_map]
      unfold Tin.resolve Tin.choices
      split
      · decide
      · split <;> decide
    · decide
  change ((prepare x).flatMap _).length ≤ 2
  rw [prepare,links_eq]
  split
  · rw [List.flatMap_singleton]
    dsimp only
    split
    · rw [List.flatMap_singleton,List.length_map]
      exact limit _
    · decide
  · simp

def corpus := [("RV 4.8.3c","dAti".toList),("RV 7.90.3b","DAti".toList)]

def giving : Input := ⟨.da,"RV 4.8.3c",corpus,{opening := .rc}⟩

def placing : Input :=
  ⟨.dha,"RV 7.90.3b",corpus,EndingTone.afterWord {key := "dhiṣaṇā",kind := .sup}⟩

theorem attested :
    grammar.outputs giving = [("dāti",[.udatta,.anudatta])] ∧
    grammar.outputs placing = [("dhāti",[.anudatta,.anudatta])] :=
  ⟨rfl,rfl⟩

/-- Predicted dhā́ti if the pāda starts at the verb, all other data
unchanged. Neither this shift nor the two diagnostics is a quotation. -/
theorem controls :
    grammar.outputs {placing with context := {placing.context with opening := .rc}} =
      [("dhāti",[.udatta,.anudatta])] ∧
    grammar.outputs {giving with texts := [("RV 4.8.3c","dadAti".toList)]} = [] ∧
    grammar.outputs {placing with locus := "RV 4.8.3c"} = [] :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.SignWitness
