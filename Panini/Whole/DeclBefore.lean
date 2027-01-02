import Panini.Whole.PrePause
import Panini.Certified.SoundRestrictions

/-!
# Ordinary short-a inflection through internal ṇatva

Use the ordinary masculine and neuter requests of Whole.Nominal.
The input is an eligible stem, with case and count given. Check
the IAST interface and count and run the actual indexed attachment
and resolution. Leave the right edge available for a later stage.
In particular, a final s, t or m is still present. The Boolean tells
whether the affixed cell was dual, including cells not ending in e.

For the internal scan use the reading of Integration.Retroflex.
A stem has already undergone any lexical changes. Treat the spelling
of diphthongs and aspirates letter by letter for the sole purpose
of trigger and transparency tests. The second letter in each passes
the scan. The comparison with Certified.ClusterChanges checks a source
in this same word, including the intervening e or ā. A final dental
n is subject to Certified.SoundRestrictions even in the presence of
a trigger. This is the ordinary, noncompound fragment without special
lexical prohibitions, accent, pause or next-word operations.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.37.htm
-/

namespace Panini.Whole.DeclBefore
open Batch Certified Integration
open B063 (Case Count)
open Grammar.Paradigm (Gender)
open Nominal (Request BaseOf Numbered underlying scan writes)

def ending (b : String) (g : Gender) (d : Case) (n : Count) : String :=
  writes (scan b) (underlying g d n)

def run (x : Request) : List (String × String × Bool) :=
  ((prePause false).run x).map fun p =>
    (p.2.base,writes (scan p.2.base) p.2.text,p.1.2.1.num == .du)

-- connects: Panini.Whole.PrePause | Panini.Whole.Surface | run_iff | Use the attached number and the resolved tail with the internal nasal scan, preserving all final consonants.
theorem run_iff (x : Request) (b s : String) (du : Bool) :
    (b,s,du) ∈ run x ↔ BaseOf x.stem b ∧
      ∃ n, Numbered x.count n ∧ s = ending b x.gender x.cas n ∧ du = (n == .du) := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨⟨i,a,r⟩,u⟩,h,p⟩
    obtain ⟨⟨z,n,hb,hn,_,ha⟩,_,_,ht⟩ := (pre_exact ..).mp h
    change a = _ at ha
    change u = _ at ht
    subst u a
    cases p
    exact ⟨hb,n,hn,rfl,rfl⟩
  · rintro ⟨hb,n,hn,rfl,rfl⟩
    let a := Nominal.attachAt x b n
    let r := (Nominal.site x.cas n).map Boundary.principal
    refine ⟨((Nominal.cellIndex x.cas n,a,r),⟨b,underlying x.gender x.cas n⟩),
      (pre_exact ..).mpr ?_,rfl⟩
    exact ⟨⟨b,n,hb,hn,(Nominal.recitations ..).1,rfl⟩,rfl,
      (Nominal.decision_iff ..).mpr rfl,rfl⟩

theorem run_eq (x : Request) (b : String) (n : Count) (hb : BaseOf x.stem b)
    (hn : Numbered x.count n) :
    run x = [(b,ending b x.gender x.cas n,n == .du)] := by
  have l : (run x).length = 1 := by
    rw [run,List.length_map,← List.length_map (f := Prod.snd),← Pass.outputs,
      pre_eq false x b n hb hn]
    rfl
  have h := (run_iff x b _ _).mpr ⟨hb,n,hn,rfl,rfl⟩
  obtain ⟨p,k⟩ := List.length_eq_one_iff.mp l
  rw [k,List.mem_singleton] at h
  rw [k,h]

theorem empty_iff (x : Request) : run x = [] ↔ ¬ Nominal.Domain x := by
  rw [run,List.map_eq_nil_iff]
  have h : Nominal.Domain x ↔ (prePause false).run x ≠ [] := (prePause false).productive x
  rw [h,ne_eq,Decidable.not_not]

/-! ## Giving the scan a source and a target

The three susceptible endings are ena, ānām and āni. Compare ān,
which has the same kind of source and a nonempty interval, but no
material left in the word after the target. -/

open ClusterChanges (Letter lit propose)

def segment : Char → Letter
  | 'a' => lit .a | 'ā' => .plain .aa | 'i' => lit .i | 'ī' => .plain .ii
  | 'u' => lit .u | 'ū' => .plain .uu | 'ṛ' => lit .«ṛ» | 'ṝ' => .plain .rr
  | 'ḷ' => lit .«ḷ» | 'e' => lit .e | 'o' => lit .o
  | 'k' => lit .k | 'g' => lit .g | 'ṅ' => lit .«ṅ»
  | 'c' => lit .c | 'j' => lit .j | 'ñ' => lit .«ñ»
  | 'ṭ' => lit .«ṭ» | 'ḍ' => lit .«ḍ» | 'ṇ' => lit .«ṇ»
  | 't' => lit .t | 'd' => lit .d | 'n' => lit .n
  | 'p' => lit .p | 'b' => lit .b | 'm' => lit .m
  | 'y' => lit .y | 'r' => lit .r | 'l' => lit .l | 'v' => lit .v
  | 'ś' => lit .«ś» | 'ṣ' => lit .«ṣ» | 's' => lit .s | 'h' => lit .h
  | 'ṃ' => .anusvara | _ => .other

theorem alphabet : ∀ a ∈ Retroflex.alphabet,
    ClusterChanges.cause (segment a) = Retroflex.trigger a ∧
    ClusterChanges.through (segment a) = Retroflex.clear a := by decide +kernel

def span (src : Char) (gap : List Char) (v : Char) (out : Sound) :=
  propose (segment src) (gap.map segment ++ [segment v]) out

def turn (src : Char) (gap : List Char) (v : Char) (tail : List Char) :=
  ClusterChanges.separated ⟨span src gap v .«ṇ»,0,0⟩ &&
    !SoundRestrictions.boundary ⟨span src gap v .n,tail.map segment⟩

private theorem path (src : Char) (gap : List Char) (v : Char) (out : Sound)
    (h : src ∈ Retroflex.alphabet) (g : ∀ a ∈ gap, a ∈ Retroflex.alphabet)
    (hv : v = 'e' ∨ v = 'ā') :
    ClusterChanges.Path (span src gap v out) ↔
      Retroflex.trigger src = true ∧ gap.all Retroflex.clear = true := by
  have a : ClusterChanges.through (segment v) = true := by rcases hv with rfl | rfl <;> rfl
  rw [← ClusterChanges.sound_iff]
  simp [span,propose,ClusterChanges.soundPath,ClusterChanges.Unit.clear,
    ClusterChanges.Unit.spell,(alphabet _ h).1,List.all_append,a]
  intro _
  exact forall_congr' (fun x => forall_congr' (fun m => by rw [(alphabet x (g x m)).2]))

theorem turn_iff (src : Char) (gap : List Char) (v : Char) (tail : List Char)
    (h : src ∈ Retroflex.alphabet) (g : ∀ a ∈ gap, a ∈ Retroflex.alphabet)
    (hv : v = 'e' ∨ v = 'ā') :
    turn src gap v tail = true ↔ Retroflex.trigger src = true ∧
      gap.all Retroflex.clear = true ∧ tail ≠ [] := by
  have singleton (xs : List Char) : xs.flatMap (fun a => [segment a]) = xs.map segment := by
    induction xs <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.map_cons,List.map_nil]
  have grow : ClusterChanges.Changes (span src gap v .«ṇ») := by
    simp [ClusterChanges.Changes,span,propose,List.flatMap_map,Function.comp_def,
      ClusterChanges.Unit.spell,singleton]
  have keep : ClusterChanges.Keeps (span src gap v .n) := by
    simp [ClusterChanges.Keeps,span,propose,List.flatMap_map,Function.comp_def,
      ClusterChanges.Unit.spell,singleton]
  have nonempty : (span src gap v .«ṇ»).gap ≠ [] := by simp [span,propose]
  simp only [turn,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
    SoundRestrictions.exactBoundaryVeto.iff_spec,SoundRestrictions.AtEdge,
    path src gap v _ h g hv,grow,keep,nonempty]
  cases tail with
  | nil =>
    simp [and_assoc]
    exact fun a b _ => ⟨a,b⟩
  | cons x xs =>
    simp [and_assoc]
    exact fun _ _ => ⟨nonempty,fun _ _ => ⟨_,fun h => (h rfl).elim⟩⟩

def Permitted (b : String) (v : Char) (tail : List Char) :=
  ∃ pre src gap, b.data = pre ++ src :: gap ∧ turn src gap v tail = true

theorem permitted_iff {stem b : String} (hb : BaseOf stem b) (v : Char)
    (tail : List Char) (hv : v = 'e' ∨ v = 'ā') :
    Permitted b v tail ↔ Retroflex.Live b ∧ tail ≠ [] := by
  have atSource (pre : List Char) (src : Char) (gap : List Char)
      (p : b.data = pre ++ src :: gap) :
      turn src gap v tail = true ↔ Retroflex.trigger src = true ∧
        gap.all Retroflex.clear = true ∧ tail ≠ [] :=
    turn_iff src gap v tail (hb.2.2 _ (by simp [p]))
      (fun a m => hb.2.2 a (by simp [p,m])) hv
  constructor
  · rintro ⟨pre,src,gap,p,t⟩
    obtain ⟨a,c,k⟩ := (atSource _ _ _ p).mp t
    exact ⟨⟨pre,src,gap,p,a,c⟩,k⟩
  · rintro ⟨⟨pre,src,gap,p,a,c⟩,k⟩
    exact ⟨pre,src,gap,p,(atSource _ _ _ p).mpr ⟨a,c,k⟩⟩

/-- The only dental n in a resolved ending, if present, is second.
Keep the rest of the ending so its emptiness can be tested. -/
def target (u : String) : Option (Char × List Char) :=
  match u.data with
  | v :: 'n' :: tail => some (v,tail)
  | _ => none

theorem locations (g : Gender) (d : Case) (n : Count) :
    (match target (underlying g d n) with
    | none => decide ('n' ∉ (underlying g d n).data)
    | some (v,tail) => decide ((v = 'e' ∨ v = 'ā') ∧ 'n' ∉ tail)) = true := by
  cases g <;> cases d <;> cases n <;> decide

def Spells (b u s : String) :=
  match target u with
  | none => s = u
  | some (v,tail) =>
    (Permitted b v tail ∧ s = String.mk (v :: 'ṇ' :: tail)) ∨
    (¬ Permitted b v tail ∧ s = String.mk (v :: 'n' :: tail))

private theorem emitted (live : Bool) (g : Gender) (d : Case) (n : Count) :
    writes live (underlying g d n) =
    match target (underlying g d n) with
    | none => underlying g d n
    | some (v,tail) =>
      String.mk (v :: (if live = true ∧ tail ≠ [] then 'ṇ' else 'n') :: tail) := by
  cases g <;> cases d <;> cases n <;> cases live <;> rfl

theorem spells_iff {stem b : String} (hb : BaseOf stem b)
    (g : Gender) (d : Case) (n : Count) (s : String) :
    Spells b (underlying g d n) s ↔ s = ending b g d n := by
  have loc := locations g d n
  rw [ending,emitted,Spells]
  cases k : target (underlying g d n) with
  | none => rfl
  | some q =>
    obtain ⟨v,tail⟩ := q
    rw [k] at loc
    change decide ((v = 'e' ∨ v = 'ā') ∧ 'n' ∉ tail) = true at loc
    have p := (of_decide_eq_true loc).1
    simp only [permitted_iff hb v tail p,← Nominal.scan_iff]
    by_cases h : scan b = true ∧ tail ≠ [] <;> simp [h]

-- connects: Panini.Certified.ClusterChanges | Panini.Certified.SoundRestrictions | licensed | Reachable same-word sources govern internal ṇ while the final dental of masculine accusative plural survives.
-- connects: Panini.Whole.PrePause | Panini.Certified.ClusterChanges | licensed | A trigger must reach the n of the ending actually chosen by the affix and conflict passes.
theorem licensed (x : Request) (b s : String) (du : Bool) :
    (b,s,du) ∈ run x ↔ BaseOf x.stem b ∧ ∃ n, Numbered x.count n ∧
      Spells b (underlying x.gender x.cas n) s ∧ du = (n == .du) := by
  rw [run_iff]
  apply and_congr_right
  intro hb
  simp only [spells_iff hb]

theorem changes (b : String) (g : Gender) (d : Case) (n : Count) :
    ending b g d n ≠ underlying g d n ↔ Retroflex.Live b ∧
      ((d = .instr ∧ n = .sg) ∨ (d = .gen ∧ n = .pl) ∨
        (g = .neuter ∧ (d = .nom ∨ d = .acc) ∧ n = .pl)) := by
  rw [ending,← Nominal.scan_iff]
  cases scan b with
  | false => simp [writes]
  | true => cases g <;> cases d <;> cases n <;> decide

/-! ## Positive cases, blockers and exclusion of pause forms -/

theorem samples :
    run ⟨"rāma",.masc,.instr,1⟩ = [("rām","eṇa",false)] ∧
    run ⟨"rāma",.masc,.acc,4⟩ = [("rām","ān",false)] ∧
    run ⟨"rāma",.masc,.gen,4⟩ = [("rām","āṇām",false)] ∧
    run ⟨"kṣetra",.neuter,.nom,3⟩ = [("kṣetr","āṇi",false)] ∧
    run ⟨"kāṣṭha",.neuter,.acc,3⟩ = [("kāṣṭh","āni",false)] ∧
    run ⟨"kṛṣṇa",.masc,.instr,1⟩ = [("kṛṣṇ","ena",false)] ∧
    run ⟨"phala",.neuter,.nom,2⟩ = [("phal","e",true)] ∧
    run ⟨"phala",.neuter,.loc,1⟩ = [("phal","e",false)] ∧
    run ⟨"deva",.masc,.gen,2⟩ = [("dev","ayos",true)] ∧
    run ⟨"deva",.masc,.abl,1⟩ = [("dev","āt",false)] := by
  repeat' first | apply And.intro | decide +kernel

theorem controls :
    run ⟨"rāma",.masc,.nom,0⟩ = [] ∧
    run ⟨"nadī",.neuter,.gen,3⟩ = [] ∧
    run ⟨"a",.neuter,.nom,1⟩ = [] ∧
    ("rām","āṇ",false) ∉ run ⟨"rāma",.masc,.acc,5⟩ ∧
    ("dev","ayoḥ",true) ∉ run ⟨"deva",.masc,.gen,2⟩ ∧
    ("dev","ād",false) ∉ run ⟨"deva",.masc,.abl,1⟩ := by
  decide +kernel

end Panini.Whole.DeclBefore
