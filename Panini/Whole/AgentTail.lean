import Panini.Certified.AgentNouns
import Panini.Certified.Absolutives
import Panini.Certified.LexicalChanges
import Panini.Whole.DutyStem

/-!
# Which upapada formations have a silent suffix?

We enumerate the marked formations of a single analyzed predication
under 3.2.36, 41–46, 50–51, 54–55, 57–58, 60 and 62–63. These are the
local proposals of Certified.AgentNouns, before competition with other
prescriptions. Several proposals can agree on the same marked string.
The result records that string once. Conversely, two different marked
formations are kept even when their residues coincide.

Keep the nominal constituents and cvi history, reverse the nearest-first
preverb list for output and allow the two stipulated edits of śiras and han. At the
suffix boundary we compute the ordinary 3.4.113–114 class and the
residue after marker loss and 6.1.67. The deleted ś still matters for
classification. In kvin and ṇvi, i is recitational as in
Certified.LexicalChanges and Whole.OfferingKrt. We isolate the suffix
after any earlier glide work. No prediction of changes to the adjacent
base, class signs, compound junction, inflection or accent. In particular
a zero residue does not imply a bare-root analysis.

Lexical and semantic distinctions, including the opaque-name reading
and the nonagent meanings of āśita-bhū, follow the readings documented
at each certificate in Certified.AgentNouns. For the ordinary designation
before Vedic overrides see Certified.Absolutives. For nasal i of ṇini
see Derivation.Habitual.taught.
* [Kāśikā on the grants](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
* [Kāśikā on the loss of vi](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm)
-/

namespace Panini.Whole.AgentTail

open Batch Certified Derivation
open AgentNouns
open B008 (Phone oral)
open B063 (Class)

inductive Ending where
  | khash | khac | an | da | nini | tak | khisnuc | khukan | kvin | kan | nvi
  deriving DecidableEq

def Ending.key : Ending → String
  | .khash => "khaś" | .khac => "khac" | .an => "aṇ" | .da => "ḍa"
  | .nini => "ṇini" | .tak => "ṭak" | .khisnuc => "khiṣṇuc" | .khukan => "khukañ"
  | .kvin => "kvin" | .kan => "kañ" | .nvi => "ṇvi"

def endings : List Ending :=
  [.khash,.khac,.an,.da,.nini,.tak,.khisnuc,.khukan,.kvin,.kan,.nvi]

theorem listed (a : Ending) : a ∈ endings := by cases a <;> decide

theorem distinct (a b : Ending) : a.key = b.key → a = b := by
  cases a <;> cases b <;> decide

/-- A single test on an arbitrary proposed decision. There is no
caller-supplied rule number or restriction on which rule may license it. -/
def check (q : Query) :=
  sun q || fort q || scrape q || fear q || welfare q || fed q || named q ||
  dispel q || behead q || power q || craft q || become q || touch q ||
  likeness q || share q || endure q

def Licensed (q : Query) :=
  SunSpec q ∨ FortSpec q ∨ ScrapeSpec q ∨ FearSpec q ∨ WelfareSpec q ∨
  FedSpec q ∨ NamedSpec q ∨ DispelSpec q ∨ BeheadSpec q ∨ PowerSpec q ∨
  CraftSpec q ∨ BecomeSpec q ∨ TouchSpec q ∨ LikenessSpec q ∨
  ShareSpec q ∨ EndureSpec q

theorem check_iff (q : Query) : check q = true ↔ Licensed q := by
  simp only [check, Bool.or_eq_true, exactSun.iff_spec, exactFort.iff_spec,
    exactScrape.iff_spec, exactFear.iff_spec, exactWelfare.iff_spec, exactFed.iff_spec,
    exactNamed.iff_spec, exactDispel.iff_spec, exactBehead.iff_spec, exactPower.iff_spec,
    exactCraft.iff_spec, exactBecome.iff_spec, exactTouch.iff_spec, exactLikeness.iff_spec,
    exactShare.iff_spec, exactEndure.iff_spec, Licensed, or_assoc]

/-- Probe exactly one possible host per suffix. The original frame,
including the unedited root and head, remains the input to the test. -/
def host (f : Frame) : Ending → Frame
  | .nini => if f.word == "śiras" then {f with word := "śīrṣa"} else f
  | .tak => if ["pāṇi","tāḍa"].contains f.word then {f with base := shortened f.base} else f
  | _ => f

def marked (f : Frame) (a : Ending) := build (host f a) a.key

def choices (f : Frame) :=
  endings.filter fun a => check ⟨f,.grant (marked f a)⟩

theorem choices_iff (f : Frame) (a : Ending) :
    a ∈ choices f ↔ Licensed ⟨f,.grant (marked f a)⟩ := by
  rw [choices,List.mem_filter,check_iff,and_iff_right (listed a)]

private theorem ordinary {f : Frame} {xs : List Part} (a : Ending)
    (h : Takes ⟨f,.grant xs⟩ a.key) (e : host f a = f) :
    ∃ b, xs = marked f b := by
  obtain ⟨ys,w,g⟩ := h
  exact ⟨a,by rw [marked,e,Decision.grant.inj w]; exact (formation_iff ..).mp g⟩

/-- Exhaustiveness of the search, including both adjusted hosts. This
starts from a relationally licensed list of arbitrary length and shape. -/
theorem exhaustive (f : Frame) (xs : List Part) (h : Licensed ⟨f,.grant xs⟩) :
    ∃ a, xs = marked f a := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ordinary .khash h.2.2 rfl
  · exact ordinary .khac h.2.2 rfl
  · exact ordinary .khac h.2.2.2 rfl
  · exact ordinary .khac h.2.2.2 rfl
  · exact h.2.2.2.elim (fun t => ordinary .an t rfl) (fun t => ordinary .khac t rfl)
  · exact ordinary .khac h.2.2.2.2.2 rfl
  · exact ordinary .khac h.2.2.2.2 rfl
  · exact ordinary .da h.2.2.2 rfl
  · rcases h.2.2 with ⟨eq,ys,w,g⟩|⟨eq,ys,w,g⟩
    · change f.word = "kumāra" at eq
      rw [Decision.grant.inj w]
      refine ⟨.nini,?_⟩
      have unaltered : host f .nini = f := by simp [host,eq]
      rw [marked,unaltered]
      simpa only [← eq] using (formation_iff ..).mp g
    · change f.word = "śiras" at eq
      rw [Decision.grant.inj w]
      refine ⟨.nini,?_⟩
      simpa [marked,host,Ending.key,eq] using (formation_iff ..).mp g
  · refine ordinary .tak h.2.2.2.2.2 ?_
    have o : f.word = "hastin" ∨ f.word = "kapāṭa" := h.2.2.1
    rcases o with e|e <;> simp [host,e]
  · obtain ⟨_,b,o,_,ys,w,g⟩ := h
    change f.base = .root "han" at b
    change f.word = "pāṇi" ∨ f.word = "tāḍa" at o
    rw [Decision.grant.inj w]
    refine ⟨.tak,?_⟩
    have gh : shortened (.root "han") = .root "gh" := by decide
    rcases o with e|e <;>
      simpa [marked,host,Ending.key,b,e,gh] using (formation_iff ..).mp g
  · exact h.2.2.2.2.elim (fun t => ordinary .khisnuc t rfl)
      (fun t => ordinary .khukan t rfl)
  · exact ordinary .kvin h.2.2.2 rfl
  · exact h.2.2.2.2.elim (fun t => ordinary .kan t rfl) (fun t => ordinary .kvin t rfl)
  · exact ordinary .nvi h.2.2 rfl
  · exact ordinary .nvi h.2.2.2 rfl

theorem last (f : Frame) (a : Ending) :
    (marked f a).getLast? = some (.krt a.key) := by
  simp [marked,build]

theorem recover (f : Frame) (xs : List Part) (a : Ending) :
    (a ∈ choices f ∧ xs = marked f a) ↔
    Licensed ⟨f,.grant xs⟩ ∧ xs.getLast? = some (.krt a.key) := by
  rw [choices_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,last f a⟩
  · rintro ⟨h,k⟩
    obtain ⟨b,rfl⟩ := exhaustive _ _ h
    rw [last] at k
    obtain rfl := distinct _ _ (Part.krt.inj (Option.some.inj k))
    exact ⟨h,rfl⟩

/-! ## The two views of the same suffix

The key used by the morphological rules does not print the nasalization
of the last i of ṇini. The phonetic instruction preserves it. -/

def kh : Phone := .c (.stop .velar .voicelessAsp)
def ka : Phone := .c (.stop .velar .voiceless)
def ca : Phone := .c (.stop .palatal .voiceless)
def palatalN : Phone := .c (.stop .palatal .nasal)
def retroN : Phone := .c (.stop .retroflex .nasal)
def dentalN : Phone := .c (.stop .dental .nasal)

def taught : Ending → List Phone
  | .khash => [kh, oral .a, .c .sh]
  | .khac => [kh, oral .a, ca]
  | .an => [oral .a, retroN]
  | .da => [.c (.stop .retroflex .voiced), oral .a]
  | .nini => [retroN, oral .i, dentalN, .v .i .unspecified true]
  | .tak => [.c (.stop .retroflex .voiceless), oral .a, ka]
  | .khisnuc => [kh, oral .i, .c .ss, retroN, oral .u, ca]
  | .khukan => [kh, oral .u, ka, oral .a, palatalN]
  | .kvin => [ka, .c .v, oral .i, dentalN]
  | .kan => [ka, oral .a, palatalN]
  | .nvi => [retroN, .c .v, oral .i]

def log (a : Ending) := Markers.parse (.affix false false) (taught a)
def blocks (a : Ending) := (log a).map (DutyStem.block ∘ Markers.Event.piece)
def raw (a : Ending) := (blocks a).flatMap ItMarkers.Block.overt
def marks (a : Ending) := Markers.deleted (log a)

theorem citation (a : Ending) :
    (Markers.spell (Markers.source (log a))).toList.filter (· != '̐') = a.key.toList := by
  unfold log
  rw [(Markers.accounting ..).1]
  cases a <;> rfl

/-- Independent phone sequences after simultaneous marker loss. The
newly final n of ṇini does not return to the original marker scan. -/
def retained : Ending → List Phone
  | .nini => [oral .i, dentalN]
  | .khisnuc => [oral .i, .c .ss, retroN, oral .u]
  | .khukan => [oral .u, ka, oral .a]
  | .kvin | .nvi => [.c .v, oral .i]
  | _ => [oral .a]

theorem after_markers (a : Ending) : raw a = retained a := by
  have good : ItMarkers.deletionSpec ⟨blocks a,retained a⟩ := by
    constructor
    · cases a <;> first
        | exact ⟨_,[],List.mem_cons_self⟩
        | exact ⟨_,[],List.mem_cons_of_mem _ List.mem_cons_self⟩
    · cases a <;> repeat' constructor
  have ok := (ItMarkers.exactDeletion.iff_spec _).mpr good
  simp only [ItMarkers.erase,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

def tag (p : Phone) : Char :=
  if p == kh then 'K' else (Markers.spell [p]).toList.headD ' '

def designation (a : Ending) (c : Class) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := (marks a).map tag, out := [c]}

def classes (a : Ending) :=
  [Class.sarvadhatuka,.ardhadhatuka].filter fun c =>
    Absolutives.assigns (designation a c) c

def kind (a : Ending) : Class := if a = .khash then .sarvadhatuka else .ardhadhatuka

theorem classified (a : Ending) : classes a = [kind a] := by
  have sh : 'ś' ∈ (marks a).map tag ↔ a = .khash := by cases a <;> decide
  have s : Absolutives.assigns (designation a .sarvadhatuka) .sarvadhatuka = true ↔
      a = .khash := by
    rw [Absolutives.exactSarva.iff_spec]
    simp [Absolutives.SarvaSpec,designation,sh]
  have r : Absolutives.assigns (designation a .ardhadhatuka) .ardhadhatuka = true ↔
      a ≠ .khash := by
    rw [Absolutives.exactRemainder.iff_spec]
    simp [Absolutives.RemainderSpec,designation,sh]
  simp only [classes,List.filter_cons,List.filter_nil,s,r]
  by_cases h : a = .khash <;> simp [h,kind]

/-- Translation of precisely the residue alphabet into the inventory
of 6.1.67. No phonetic material in this window is discarded. -/
def project : Phone → Option B126.Phone
  | .v .a _ false => some (.p .a)
  | .v .i _ false => some (.p .i)
  | .v .u _ false => some (.p .u)
  | .c .ss => some (.p .«ṣ»)
  | .c .v => some (.p .v)
  | .c (.stop .dental .nasal) => some (.p .n)
  | .c (.stop .retroflex .nasal) => some (.p .«ṇ»)
  | .c (.stop .velar .voiceless) => some (.p .k)
  | _ => none

def vi (r : List Phone) : LexicalChanges.ViSite :=
  let text := r.filterMap project
  ⟨[],.krt,text,if text == [.p .v,.p .i] then text.dropLast else text,[]⟩

theorem complete_alphabet (a : Ending) :
    (vi (raw a)).citation.length = (raw a).length := by
  rw [after_markers]
  cases a <;> rfl

-- connects: Panini.Certified.ItMarkers | Panini.Certified.LexicalChanges | vanishes | The actual sequence after marker loss supplies the vi citation and a singleton working body only for kvin and ṇvi.
theorem vanishes (a : Ending) :
    LexicalChanges.loseVi (vi (raw a)) = true ↔ a = .kvin ∨ a = .nvi := by
  rw [LexicalChanges.exactVi.iff_spec,after_markers]
  unfold LexicalChanges.LostVi
  cases a <;> decide

def pronounce (a : Ending) :=
  if LexicalChanges.loseVi (vi (raw a)) then "" else Markers.spell (raw a)

def residue : Ending → String
  | .nini => "in" | .khisnuc => "iṣṇu" | .khukan => "uka"
  | .kvin | .nvi => ""
  | _ => "a"

theorem realized (a : Ending) : pronounce a = residue a := by
  simp only [pronounce,vanishes]
  rw [after_markers]
  cases a <;> simp [retained,residue] <;> rfl

/-! ## Joint output and inversion -/

abbrev History := List Part × Class × String

def run (f : Frame) : List History :=
  (choices f).flatMap fun a => (classes a).map fun c => (marked f a,c,pronounce a)

def Derives (f : Frame) (xs : List Part) (c : Class) (s : String) :=
  Licensed ⟨f,.grant xs⟩ ∧ ∃ a : Ending,
    xs.getLast? = some (.krt a.key) ∧ c = kind a ∧ s = residue a

theorem histories (f : Frame) :
    run f = (choices f).map fun a => (marked f a,kind a,residue a) := by
  simp only [run,classified,List.map_singleton,realized,← List.map_eq_flatMap]

-- connects: Panini.Certified.AgentNouns | Panini.Certified.Absolutives | sound_complete | The final marked affix of each licensed formation supplies the deleted ś test for its verbal class.
-- connects: Panini.Certified.AgentNouns | Panini.Certified.LexicalChanges | sound_complete | Each licensed formation retains its edited host and receives the residue determined by its own vi analysis.
theorem sound_complete (f : Frame) (xs : List Part) (c : Class) (s : String) :
    (xs,c,s) ∈ run f ↔ Derives f xs c s := by
  rw [histories,List.mem_map]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact ⟨(choices_iff ..).mp h,a,last f a,rfl,rfl⟩
  · rintro ⟨g,a,k,rfl,rfl⟩
    obtain ⟨h,rfl⟩ := (recover ..).mpr ⟨g,k⟩
    exact ⟨a,h,rfl⟩

/-- No licensed host can be lost in either handoff. -/
theorem continues (f : Frame) (xs : List Part) :
    (∃ c s, (xs,c,s) ∈ run f) ↔ Licensed ⟨f,.grant xs⟩ := by
  simp only [sound_complete,Derives]
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h
  · intro h
    obtain ⟨a,rfl⟩ := exhaustive _ _ h
    exact ⟨_,_,h,a,last f a,rfl,rfl⟩

theorem no_duplicate_grants (f : Frame) : ((run f).map Prod.fst).Nodup := by
  rw [histories,List.map_map]
  have different : ∀ a b, marked f a = marked f b → a = b := by
    intro a b e
    have k := congrArg List.getLast? e
    rw [last,last] at k
    exact distinct a b (Part.krt.inj (Option.some.inj k))
  have once : (choices f).Nodup :=
    List.Pairwise.filter _ (show endings.Nodup by decide)
  exact List.pairwise_map.mpr (once.imp fun ne e => ne (different _ _ e))

/-- With the morphological record hidden, a silent suffix can be heard
only on these four readings. In the last two, preverbs can supply the
entire support even if there is no nominal. -/
def Silent (f : Frame) :=
  ((Nominal f ∧ f.base = .root "spṛś" ∧ f.word ≠ "udaka") ∨
   (Nominal f ∧ f.base = .root "dṛś" ∧ Tyadadi f.word ∧ .perception ∉ f.traits)) ∨
  ((Supported f ∧ f.base = .root "bhaj") ∨
   (Supported f ∧ f.vedic = true ∧ f.base = .root "sah"))

private theorem same (f : Frame) (a b : String) :
    Takes (attach f a) b ↔ a = b := by
  simp [Takes,attach,formation_iff,build]

private theorem end_match (f g : Frame) (a b : String)
    (h : ∃ xs, (attach f a).out = .grant xs ∧ Formation g b xs) : a = b := by
  obtain ⟨xs,w,p⟩ := h
  have eq : build f a = build g b := (Decision.grant.inj w).trans ((formation_iff ..).mp p)
  simpa [build] using congrArg List.getLast? eq

private theorem silent_grants (f : Frame) :
    (.kvin ∈ choices f ∨ .nvi ∈ choices f) ↔ Silent f := by
  have exclude (s : String) (h : s = "kvin" ∨ s = "ṇvi") :
      ¬ BeheadSpec (attach f s) ∧ ¬ CraftSpec (attach f s) := by
    have hn : s ≠ "ṇini" := by rcases h with rfl|rfl <;> decide
    have ht : s ≠ "ṭak" := by rcases h with rfl|rfl <;> decide
    constructor
    · rintro ⟨_,_,⟨_,t⟩|⟨_,t⟩⟩ <;> exact hn (end_match _ _ _ _ t)
    · rintro ⟨_,_,_,_,t⟩
      exact ht (end_match _ _ _ _ t)
  have k := exclude "kvin" (.inl rfl)
  have n := exclude "ṇvi" (.inr rfl)
  rw [choices_iff,choices_iff]
  change (Licensed (attach f "kvin") ∨ Licensed (attach f "ṇvi")) ↔ _
  simp only [Licensed,k.1,k.2,n.1,n.2,SunSpec,FortSpec,ScrapeSpec,FearSpec,
    WelfareSpec,FedSpec,NamedSpec,DispelSpec,PowerSpec,BecomeSpec,
    TouchSpec,LikenessSpec,ShareSpec,EndureSpec,same]
  simp [Silent,attach]

theorem silent_iff (f : Frame) (c : Class) :
    (∃ xs, (xs,c,"") ∈ run f) ↔ Silent f ∧ c = .ardhadhatuka := by
  rw [← silent_grants,histories]
  constructor
  · rintro ⟨xs,h⟩
    obtain ⟨a,g,e⟩ := List.mem_map.mp h
    have eq := Prod.mk.inj (Prod.mk.inj e).2
    have zero : residue a = "" → a = .kvin ∨ a = .nvi := by cases a <;> decide
    rcases zero eq.2 with rfl|rfl
    · exact ⟨.inl g,eq.1.symm⟩
    · exact ⟨.inr g,eq.1.symm⟩
  · rintro ⟨g|g,rfl⟩
    · exact ⟨_,List.mem_map.mpr ⟨.kvin,g,rfl⟩⟩
    · exact ⟨_,List.mem_map.mpr ⟨.nvi,g,rfl⟩⟩

/-! ## Checks on whole lists

The lexical controls follow the local examples in Certified.AgentNouns.
The combined Vedic name below is a constructed overlap test of three
local prescriptions. No claim of attestation or final competition is
made for it. -/

private def good : Frame :=
  {base := .root "kṛ", word := "kṣema", traits := [.invariableCause]}

private def overlap : Frame :=
  {base := .root "sah", word := "sarva", traits := [.name], vedic := true}

theorem common_residue :
    run good =
      [([.nominal "kṣema",.verb (.root "kṛ"),.krt "khac"],.ardhadhatuka,"a"),
       ([.nominal "kṣema",.verb (.root "kṛ"),.krt "aṇ"],.ardhadhatuka,"a")] ∧
    run {base := .root "kṛ",word := "bhaya",preceding := ["a"]} =
      [([.nominal "a",.nominal "bhaya",.verb (.root "kṛ"),.krt "khac"],.ardhadhatuka,"a")] ∧
    run {base := .root "tap I",word := "lalāṭa"} =
      [([.nominal "lalāṭa",.verb (.root "tap I"),.krt "khaś"],.sarvadhatuka,"a")] := by
  decide

theorem two_supports :
    fort (attach overlap "khac") = true ∧ named (attach overlap "khac") = true ∧
    run overlap =
      [([.nominal "sarva",.verb (.root "sah"),.krt "khac"],.ardhadhatuka,"a"),
       ([.nominal "sarva",.verb (.root "sah"),.krt "ṇvi"],.ardhadhatuka,"")] ∧
    run {overlap with vedic := false} =
      [([.nominal "sarva",.verb (.root "sah"),.krt "khac"],.ardhadhatuka,"a")] := by
  decide

theorem edited :
    run {base := .root "han", word := "śiras"} =
      [([.nominal "śīrṣa",.verb (.root "han"),.krt "ṇini"],.ardhadhatuka,"in")] ∧
    run {base := .root "han", word := "pāṇi",traits := [.artisan]} =
      [([.nominal "pāṇi",.verb (.root "gh"),.krt "ṭak"],.ardhadhatuka,"a")] ∧
    run {base := .root "han", word := "hastin",traits := [.human,.unaidedPower]} =
      [([.nominal "hastin",.verb (.root "han"),.krt "ṭak"],.ardhadhatuka,"a")] := by
  decide

private def rich : Frame :=
  {base := .root "bhū", word := "āḍhya", link := .agent,
    traits := [.expressedSource], holdsAfter := true}

theorem becoming :
    run rich =
      [([.nominal "āḍhya",.verb (.root "bhū"),.krt "khiṣṇuc"],.ardhadhatuka,"iṣṇu"),
       ([.nominal "āḍhya",.verb (.root "bhū"),.krt "khukañ"],.ardhadhatuka,"uka")] ∧
    run {rich with traits := [.expressedSource,.cvi]} = [] ∧
    run {base := .root "bhū",word := "āśita",link := .agent,meaning := .instrument} =
      [([.nominal "āśita",.verb (.root "bhū"),.krt "khac"],.ardhadhatuka,"a")] := by
  decide

theorem preverbs :
    run {base := .root "han",word := "tamas",prep := ["apa"]} =
      [([.nominal "tamas",.preverb "apa",.verb (.root "han"),.krt "ḍa"],.ardhadhatuka,"a")] ∧
    run {base := .root "han",word := "tamas",prep := ["apa","sam"]} = [] ∧
    run {base := .root "bhaj",word := "",link := .absent,prep := ["pra"]} =
      [([.preverb "pra",.verb (.root "bhaj"),.krt "ṇvi"],.ardhadhatuka,"")] ∧
    run {base := .root "bhaj",word := "",link := .absent} = [] := by
  decide

theorem lexical_scope :
    run {base := .root "kaṣ",word := "karīṣa"} =
      [([.nominal "karīṣa",.verb (.root "kaṣ"),.krt "khac"],.ardhadhatuka,"a")] ∧
    run {base := .root "spṛś",word := "jala",link := .means} =
      [([.nominal "jala",.verb (.root "spṛś"),.krt "kvin"],.ardhadhatuka,"")] ∧
    run {base := .root "spṛś",word := "udaka",link := .means} = [] ∧
    run {base := .root "dṛś",word := "tad"} =
      [([.nominal "tad",.verb (.root "dṛś"),.krt "kvin"],.ardhadhatuka,""),
       ([.nominal "tad",.verb (.root "dṛś"),.krt "kañ"],.ardhadhatuka,"a")] ∧
    run {base := .root "dṛś",word := "tad",traits := [.perception]} = [] := by
  decide

end Panini.Whole.AgentTail
