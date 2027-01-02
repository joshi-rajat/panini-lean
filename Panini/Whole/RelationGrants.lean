import Panini.Certified.ActionRelations
import Panini.Certified.PronounScope
import Panini.Certified.ItMarkers
import Panini.Certified.StemElisions
import Panini.Certified.RootGrades

/-!
# From the special grants of 3.3.73–93 to the two sources of ghn

Enumerate the licensed combinations of host, marked affix and instruction,
then read the affix and perform the medial loss and initial change of han.
For stamba the k of ka licenses loss before its audible a. With upa the
loss already belongs to the nominal prescription. Both expose n to h.
The ñ of ghañ can trigger the initial change even without that adjacency.

The input has Certified.ActionRelations' interpretation including lexical
marks, preverbs, companion, measurements and facts. For the eight entries
in Labels.Root use full lexical keys below. Only these keys determine ghu,
even given a stale ghu fact. We take the union of local grants before
competition outside this interval. A shared grant appears once. This is
a record of the two selected han operations with the suffix in a separate
field. Host spelling is IAST, suffix and markers are segmented SLP1.
There is no augment or marker transfer in these windows. Leave other
operations pending, including grades, the a of vadha, junction, accent
realization, obligatory extension of ktri and inflection.

The lexical readings and the stamba alternatives follow the sources at
Certified.ActionRelations.exactBattle through exactVessel, especially
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
For the lexical exclusions, the marker sites and the two host changes see
Certified.PronounScope.exactGhu, Certified.ItMarkers.exactFinal and
exactLashaku, and the Kāśikā on 6.4.98 and 7.3.54
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm
-/

namespace Panini.Whole.RelationGrants

open Certified ActionRelations
open Batch.B008 (Phone oral)

/-- The ghu classifier uses entry identity even where current sounds coincide. -/
def entry : String → Labels.Root
  | "ḍudāñ" => .«ḍudāñ» | "dāṇ" => .«dāṇ» | "do" => .«do» | "deṅ" => .«deṅ»
  | "ḍudhāñ" => .«ḍudhāñ» | "dheṭ" => .«dheṭ» | "dāp" => .«dāp» | "daip" => .daip
  | _ => .other

/-- Only the ki rules need the reconstructed designation. -/
def forKi (x : Input) : Input :=
  {x with facts := if Labels.ghu (entry x.key) then [.ghu] else []}

theorem ghu_iff (x : Input) :
    .ghu ∈ (forKi x).facts ↔ PronounScope.ghuRoots (entry x.key) := by
  rw [← PronounScope.exactGhu.iff_spec]
  cases h : Labels.ghu (entry x.key) <;> simp [forKi,h]

inductive Ending where
  | ap | ghan | ka | ktri | athuc | nang | nan | ki
  deriving DecidableEq

def code : Ending → Suffix
  | .ap => .ap | .ghan => .ghan | .ka => .ka | .ktri => .ktri
  | .athuc => .athuc | .nang => .nang | .nan => .nan | .ki => .ki

private theorem code_inj {a b : Ending} (h : code a = code b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

structure Draft where
  host : String
  ending : Ending
  instruction : Instruction
  deriving DecidableEq

def plain (w : String) (a : Ending) : Draft := ⟨w,a,.ordinary⟩

def site (x : Input) (d : Draft) : Query :=
  ⟨x,x.left,d.host,.add (code d.ending) d.instruction⟩

def kiCheck (x : Input) (d : Draft) :=
  let q := site (forKi x) d
  applyOne prefixedKiTest .ki .ordinary q || applyOne vesselTest .ki .ordinary q

def Ki (x : Input) (d : Draft) : Prop :=
  PronounScope.ghuRoots (entry x.key) ∧
    ((Ordinary x ∧ Governor x) ∨
      (ObjectWord x ∧ x.name = true ∧ x.sense = .locus)) ∧
    Gives (site x d) .ki

-- connects: Panini.Certified.PronounScope | Panini.Certified.ActionRelations | ki_iff | A lexical ghu is required on both routes. Only the second route needs an object word naming a locus derivation.
theorem ki_iff (x : Input) (d : Draft) : kiCheck x d = true ↔ Ki x d := by
  simp only [kiCheck,Bool.or_eq_true,exactPrefixedKi.iff_spec,exactVessel.iff_spec,
    PrefixedKiReading,VesselReading,site,ghu_iff]
  change (Ordinary x ∧ PronounScope.ghuRoots (entry x.key) ∧ Governor x ∧
          Gives (site x d) .ki) ∨
      (PronounScope.ghuRoots (entry x.key) ∧ ObjectWord x ∧ x.name = true ∧
       x.sense = .locus ∧ Gives (site x d) .ki) ↔ _
  constructor
  · rintro (⟨o,g,p,y⟩ | ⟨g,w,n,l,y⟩)
    · exact ⟨g,.inl ⟨o,p⟩,y⟩
    · exact ⟨g,.inr ⟨w,n,l⟩,y⟩
  · rintro ⟨g,(⟨o,p⟩ | ⟨w,n,l⟩),y⟩
    · exact .inl ⟨o,g,p,y⟩
    · exact .inr ⟨g,w,n,l,y⟩

def test (x : Input) (d : Draft) :=
  let q := site x d
  callStep battleTest false q || callStep troughTest true q ||
  callStep callActionTest false q || killing q ||
  hanForms hardnessTest [("ghan",add .ap)] q ||
  hanForms districtTest [("ghan",add .ap),("ghaṇ",add .ap)] q ||
  hanForms vestibuleTest [("ghaṇ",add .ap),("ghāṇ",add .ap)] q ||
  hanForms blockTest [("ghan",add .ap)] q ||
  hanForms limbTest [("ghan",add .ap)] q ||
  hanForms hammerTest [("ghan",add .ap)] q ||
  hanForms clumpTest [("han",add .ka),("ghan",add .ap)] q ||
  hanForms barTest [("gh",add .ap)] q || vicinity q ||
  reducedHan aggregateTest q || reducedHan equalExtentTest q ||
  applyOne ktriTest .ktri .ordinary q || applyOne athucTest .athuc .ordinary q ||
  applyOne sacrificeTest .nang .ordinary q || applyOne sleepTest .nan .ordinary q ||
  kiCheck x d

def Licensed (x : Input) (d : Draft) : Prop :=
  let q := site x d
  BattleReading q ∨ TroughReading q ∨ CallActionReading q ∨ KillingReading q ∨
  HardnessReading q ∨ DistrictReading q ∨ VestibuleReading q ∨ BlockReading q ∨
  LimbReading q ∨ HammerReading q ∨ ClumpReading q ∨ BarReading q ∨
  VicinityReading q ∨ AggregateReading q ∨ EqualExtentReading q ∨
  KtriReading q ∨ AthucReading q ∨ SacrificeReading q ∨ SleepReading q ∨ Ki x d

theorem test_iff (x : Input) (d : Draft) : test x d = true ↔ Licensed x d := by
  simp only [test,Licensed,Bool.or_eq_true,exactBattle.iff_spec,exactTrough.iff_spec,
    exactCallAction.iff_spec,exactKilling.iff_spec,exactHardness.iff_spec,
    exactDistrict.iff_spec,exactVestibule.iff_spec,exactBlock.iff_spec,exactLimb.iff_spec,
    exactHammer.iff_spec,exactClump.iff_spec,exactBar.iff_spec,exactVicinity.iff_spec,
    exactAggregate.iff_spec,exactEqualExtent.iff_spec,exactKtri.iff_spec,
    exactAthuc.iff_spec,exactSacrifice.iff_spec,exactSleep.iff_spec,ki_iff,or_assoc]

/-- Host and suffix are tried in pairs. In particular no change of the
host from 3.3.83 can leak into the ka branch. -/
def pool (x : Input) : List Draft :=
  [plain "hu" .ap, plain "hau" .ap, ⟨"vadha",.ap,.finalHighOnHost⟩,
   plain x.sounds .ghan, plain "ghan" .ap, plain "ghaṇ" .ap, plain "ghāṇ" .ap,
   plain "han" .ka, plain "gh" .ap, plain "hn" .ap,
   plain x.sounds .ktri, plain x.sounds .athuc, plain x.sounds .nang,
   plain x.sounds .nan, plain x.sounds .ki]

private theorem shape {x : Input} {d : Draft} {w : String} {i : Instruction}
    (a : Ending) (h : Result (site x d) w (.add (code a) i)) :
    d = ⟨w,a,i⟩ := by
  rcases d with ⟨host,b,j⟩
  have tail : Tail.add (code b) j = .add (code a) i := h.2.2
  obtain ⟨r,s⟩ := Tail.add.inj tail
  have hw : host = w := h.2.1
  rw [hw,code_inj r,s]

private theorem covered (x : Input) (d : Draft) (h : Licensed x d) : d ∈ pool x := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [shape .ap h.2.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2]
    simp [pool,plain]
  · rcases h.2.2.2 with a|b
    · rw [shape .ap a]
      simp [pool]
    · rw [shape .ghan b]
      simp [pool,plain,site]
  · rw [shape .ap h.2.2.2]
    simp [pool,plain]
  · rcases h.2.2.2.2.2.2 with a|b
    · rw [shape .ap a]
      simp [pool,plain]
    · rw [shape .ap b]
      simp [pool,plain]
  · rcases h.2.2.2.2.2 with a|b
    · rw [shape .ap a]
      simp [pool,plain]
    · rw [shape .ap b]
      simp [pool,plain]
  · rw [shape .ap h.2.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2.2]
    simp [pool,plain]
  · rcases h.2.2.2.2 with a|b
    · rw [shape .ka a]
      simp [pool,plain]
    · rw [shape .ap b]
      simp [pool,plain]
  · rw [shape .ap h.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2]
    simp [pool,plain]
  · rw [shape .ap h.2.2.2.2]
    simp [pool,plain]
  · rw [shape .ktri h.2.2]
    simp [pool,plain,site]
  · rw [shape .athuc h.2.2]
    simp [pool,plain,site]
  · rw [shape .nang h.2.2]
    simp [pool,plain,site]
  · rw [shape .nan h.2.2]
    simp [pool,plain,site]
  · rw [shape .ki h.2.2]
    simp [pool,plain,site]

def grants (x : Input) := (pool x).filter (test x)

theorem grants_iff (x : Input) (d : Draft) : d ∈ grants x ↔ Licensed x d := by
  rw [grants,List.mem_filter,test_iff]
  exact ⟨And.right,fun h => ⟨covered x d h,h⟩⟩


/-! The eight citations have only oral vowels. Their only possible
marker sites are a laśaku initial and a consonantal final. We inspect
the original positions, so removal of k in ktri never exposes t for
a fresh pass over affix initials. -/

def citation : Ending → List Phone
  | .ap => [oral .a,.c (.stop .labial .voiceless)]
  | .ghan => [.c (.stop .velar .voicedAsp),oral .a,.c (.stop .palatal .nasal)]
  | .ka => [.c (.stop .velar .voiceless),oral .a]
  | .ktri => [.c (.stop .velar .voiceless),.c (.stop .dental .voiceless),.c .r,oral .i]
  | .athuc => [oral .a,.c (.stop .dental .voicelessAsp),oral .u,.c (.stop .palatal .voiceless)]
  | .nang => [.c (.stop .dental .nasal),oral .a,.c (.stop .velar .nasal)]
  | .nan => [.c (.stop .dental .nasal),oral .a,.c (.stop .dental .nasal)]
  | .ki => [.c (.stop .velar .voiceless),oral .i]

def letter : Phone → Char
  | .v .a .. => 'a' | .v .i .. => 'i' | .v .u .. => 'u' | .c .r => 'r'
  | .c (.stop .velar .voiceless) => 'k' | .c (.stop .velar .voicedAsp) => 'G'
  | .c (.stop .velar .nasal) => 'N' | .c (.stop .palatal .nasal) => 'Y'
  | .c (.stop .palatal .voiceless) => 'c' | .c (.stop .dental .voiceless) => 't'
  | .c (.stop .dental .voicelessAsp) => 'T' | .c (.stop .dental .nasal) => 'n'
  | .c (.stop .labial .voiceless) => 'p'
  | _ => '?'

open ItMarkers (Block)
abbrev Text := List Char

def position (a : Ending) (p : Phone × Nat) : ItMarkers.Site :=
  {domain := .affix false false, text := citation a, pos := p.2, span := [p.1]}

def mark (a : Ending) (p : Phone × Nat) :=
  ItMarkers.atEnd .mark (position a p) ||
  ItMarkers.affixStart ItMarkers.lashaku (position a p)

def Indicatory (a : Ending) (p : Phone × Nat) :=
  ItMarkers.finalSpec (position a p) ∨
  ItMarkers.startSpec ItMarkers.lashakuSpec (position a p)

theorem mark_iff (a : Ending) (p : Phone × Nat) : mark a p = true ↔ Indicatory a p := by
  rw [mark,Bool.or_eq_true,ItMarkers.exactFinal.iff_spec,ItMarkers.exactLashaku.iff_spec]
  rfl

def classify (a : Ending) (p : Phone × Nat) : Block :=
  if mark a p then .it p.1 [] else .sound p.1

inductive Scan (a : Ending) : List (Phone × Nat) → List Block → Prop where
  | nil : Scan a [] []
  | marked {p ps bs} : Indicatory a p → Scan a ps bs →
      Scan a (p :: ps) (.it p.1 [] :: bs)
  | retained {p ps bs} : ¬Indicatory a p → Scan a ps bs →
      Scan a (p :: ps) (.sound p.1 :: bs)

theorem scan_iff (a : Ending) (ps : List (Phone × Nat)) (bs : List Block) :
    Scan a ps bs ↔ bs = ps.map (classify a) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | marked h _ ih => simp only [List.map_cons,classify,mark_iff,h,if_true,ih]
    | retained h _ ih => simp only [List.map_cons,classify,mark_iff,h,if_false,ih]
  · rintro rfl
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      by_cases h : Indicatory a p
      · simpa only [List.map_cons,classify,mark_iff,h,if_true] using
          (Scan.marked h ih)
      · simpa only [List.map_cons,classify,mark_iff,h,if_false] using
          (Scan.retained h ih)

def blocks (a : Ending) := (citation a).zipIdx.map (classify a)
def removed (bs : List Block) : Text := bs.flatMap fun
  | .it p ps => (p :: ps).map letter
  | .sound _ => []
def audible (a : Ending) := ((blocks a).flatMap Block.overt).map letter
def lost (a : Ending) := removed (blocks a)

theorem inventory (a : Ending) :
    '?' ∉ (citation a).map letter ∧
    (blocks a).any (fun b => b.overt.isEmpty) = true ∧
    (String.mk (audible a), String.mk (lost a)) =
      match a with
      | .ap => ("a","p") | .ghan => ("a","GY") | .ka => ("a","k")
      | .ktri => ("tri","k") | .athuc => ("aTu","c") | .nang => ("na","N")
      | .nan => ("na","n") | .ki => ("i","k") := by
  cases a <;> decide

def Parsed (a : Ending) (s m : Text) :=
  ∃ bs ps, Scan a (citation a).zipIdx bs ∧
    ItMarkers.deletionSpec ⟨bs,ps⟩ ∧ s = ps.map letter ∧ m = removed bs

theorem parsed_iff (a : Ending) (s m : Text) :
    Parsed a s m ↔ s = audible a ∧ m = lost a := by
  have e (ps : List Phone) :
      ItMarkers.deletionSpec ⟨blocks a,ps⟩ ↔ (blocks a).flatMap Block.overt = ps := by
    rw [← ItMarkers.exactDeletion.iff_spec]
    simp only [ItMarkers.erase,(inventory a).2.1,Bool.true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨bs,ps,b,rfls,rfl,rfl⟩
    have hb : bs = blocks a := (scan_iff ..).mp b
    subst bs
    rw [← (e ps).mp rfls]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨blocks a,_,(scan_iff ..).mpr rfl,(e _).mpr rfl,rfl,rfl⟩


/-! Host changes. Silence requires the absence of *any* replacement
under the rule. -/

def Update (p : String → Prop) (w v : String) :=
  p v ∨ ((¬ ∃ u, p u) ∧ v = w)

private theorem update_iff {p : String → Prop} {b : Bool} {r : String}
    (h : ∀ u, p u ↔ b = true ∧ u = r) (w v : String) :
    Update p w v ↔ v = (if b then r else w) := by
  simp only [Update,h]
  cases b <;> simp

def penult (s m : Text) (z : Text) : StemElisions.Penult :=
  {verb := .han, left := ['h'], middle := 'a', last := 'n',
   following := {sounds := s, marks := m}, out := z}

def deleteTest (k w : String) (s m : Text) :=
  k == "han" && w == "han" && StemElisions.five (penult s m ['h','n'])

def Loss (k w : String) (s m : Text) (u : String) :=
  k = "han" ∧ w = "han" ∧ StemElisions.Five (penult s m u.data)

theorem loss_iff (k w : String) (s m : Text) (u : String) :
    Loss k w s m u ↔ deleteTest k w s m = true ∧ u = "hn" := by
  simp only [Loss,deleteTest,Bool.and_eq_true,beq_iff_eq,StemElisions.exactFive.iff_spec]
  constructor
  · rintro ⟨a,b,h⟩
    have hu : u = "hn" := congrArg String.mk h.2.2.2.2
    subst u
    exact ⟨⟨⟨a,b⟩,h⟩,rfl⟩
  · rintro ⟨⟨⟨a,b⟩,h⟩,rfl⟩
    exact ⟨a,b,h⟩

def shortened (k w : String) (s m : Text) :=
  if deleteTest k w s m then "hn" else w

def initial (w : String) (m z : Text) : RootGrades.Initial :=
  ⟨.han,.none,w.data.tail,m,z⟩

def velarTest (k w : String) (m : Text) :=
  k == "han" && (w == "han" || w == "hn") &&
  RootGrades.hanRun (initial w m ('G' :: w.data.tail))

/-- The only SLP1 digraph needed in the two possible windows is G. -/
def asHost (z : Text) :=
  String.mk (z.flatMap fun c => if c = 'G' then ['g','h'] else [c])

def Velar (k w : String) (m : Text) (u : String) :=
  k = "han" ∧ (w = "han" ∨ w = "hn") ∧
  ∃ z, RootGrades.Han (initial w m z) ∧ u = asHost z

theorem velar_iff (k w : String) (m : Text) (u : String) :
    Velar k w m u ↔ velarTest k w m = true ∧ u = asHost ('G' :: w.data.tail) := by
  simp only [Velar,velarTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    RootGrades.exactHan.iff_spec]
  constructor
  · rintro ⟨a,b,z,h,rfl⟩
    have hz : z = 'G' :: w.data.tail := h.2.2
    subst z
    exact ⟨⟨⟨a,b⟩,h⟩,rfl⟩
  · rintro ⟨⟨⟨a,b⟩,h⟩,rfl⟩
    exact ⟨a,b,_,h,rfl⟩

def prepare (k w : String) (s m : Text) :=
  let v := shortened k w s m
  if velarTest k v m then asHost ('G' :: v.data.tail) else v

def Prepared (k w : String) (s m : Text) (u : String) :=
  ∃ v, Update (Loss k w s m) w v ∧ Update (Velar k v m) v u

-- connects: Panini.Certified.StemElisions | Panini.Certified.RootGrades | prepare_iff | The initial test sees n exposed by loss, or the marker on the actual suffix.
theorem prepare_iff (k w : String) (s m : Text) (u : String) :
    Prepared k w s m u ↔ u = prepare k w s m := by
  simp only [Prepared,update_iff (loss_iff k w s m),exists_eq_left]
  exact update_iff (velar_iff k (shortened k w s m) m) _ _

structure Record where
  context : Context
  instruction : Instruction
  host : String
  suffix : Text
  markers : Text
  deriving DecidableEq

def finish (x : Input) (d : Draft) : Record :=
  let s := audible d.ending
  let m := lost d.ending
  ⟨x.left,d.instruction,prepare x.key d.host s m,s,m⟩

def run (x : Input) := (grants x).map (finish x)

def Derives (x : Input) (o : Record) :=
  ∃ d, Licensed x d ∧ o.context = x.left ∧ o.instruction = d.instruction ∧
    Parsed d.ending o.suffix o.markers ∧
    Prepared x.key d.host o.suffix o.markers o.host

-- connects: Panini.Certified.ActionRelations | Panini.Certified.ItMarkers | run_iff | Each licensed attachment supplies its own original citation to the span and deletion tests.
-- connects: Panini.Certified.ActionRelations | Panini.Certified.StemElisions | run_iff | The ka and ap choices after stamba supply different hosts and triggers to medial loss.
-- connects: Panini.Certified.ActionRelations | Panini.Certified.RootGrades | run_iff | The proximity form reaches gh through exposed n while the unchanged killing alternative reaches it through ñ.
theorem run_iff (x : Input) (o : Record) : o ∈ run x ↔ Derives x o := by
  simp only [run,List.mem_map,grants_iff,Derives,parsed_iff,prepare_iff]
  constructor
  · rintro ⟨d,h,rfl⟩
    exact ⟨d,h,rfl,rfl,⟨rfl,rfl⟩,rfl⟩
  · rcases o with ⟨c,i,w,s,m⟩
    rintro ⟨d,h,rfl,rfl,⟨rfl,rfl⟩,hw⟩
    change w = prepare x.key d.host (audible d.ending) (lost d.ending) at hw
    subst w
    exact ⟨d,h,rfl⟩


/-! Inversion on a simple han. The two outputs share both the prepared
host and the audible suffix. Their deleted markers recover the reading. -/

def strike : Input := {key := "han",sounds := "han"}

/- A mechanical scan has a third possibility. The k and i of ki
would also trigger the change if it could be attached to han. -/
private theorem candidates : ∀ d ∈ pool strike,
    (finish strike d).host = "ghn" ↔
      d = plain "han" .ka ∨ d = plain "hn" .ap ∨ d = plain "han" .ki := by
  decide

def Clump (x : Input) := x.name = true ∧ x.sense = .means ∧ Noun x "stamba"
def Proximity (x : Input) :=
  x.left.chain = [.upa] ∧ x.sense = .object ∧ .proximity ∈ x.facts

private theorem readings (x : Input) (hx : Han x) :
    (Licensed x (plain "han" .ka) ↔ Clump x) ∧
    (Licensed x (plain "hn" .ap) ↔ Proximity x) ∧
    ¬Licensed x (plain "han" .ki) := by
  have ng : ¬PronounScope.ghuRoots (entry x.key) := by
    rw [hx.1]
    change ¬PronounScope.ghuRoots .other
    simp [PronounScope.ghuRoots]
  simp [Licensed,BattleReading,TroughReading,CallActionReading,KillingReading,
    HardnessReading,DistrictReading,VestibuleReading,BlockReading,LimbReading,
    HammerReading,ClumpReading,BarReading,VicinityReading,AggregateReading,
    EqualExtentReading,KtriReading,AthucReading,SacrificeReading,SleepReading,Ki,
    Gives,Result,site,plain,code,add,hx,Clump,Proximity,ng]

def ghn (x : Input) (c : Char) : Record := ⟨x.left,.ordinary,"ghn",['a'],[c]⟩

theorem ghn_iff (x : Input) (hx : Han x) (o : Record) :
    (o ∈ run x ∧ o.host = "ghn") ↔
      (Clump x ∧ o = ghn x 'k') ∨ (Proximity x ∧ o = ghn x 'p') := by
  have k : finish x (plain "han" .ka) = ghn x 'k' := by
    unfold finish
    rw [hx.1]
    rfl
  have p : finish x (plain "hn" .ap) = ghn x 'p' := by
    unfold finish
    rw [hx.1]
    rfl
  simp only [run,List.mem_map,grants_iff]
  constructor
  · rintro ⟨⟨d,h,rfl⟩,w⟩
    have mem := covered x d h
    unfold pool at mem
    rw [hx.2] at mem
    change prepare x.key d.host (audible d.ending) (lost d.ending) = "ghn" at w
    rw [hx.1] at w
    rcases (candidates d mem).mp w with rfl|rfl|rfl
    · exact .inl ⟨(readings x hx).1.mp h,k⟩
    · exact .inr ⟨(readings x hx).2.1.mp h,p⟩
    · exact ((readings x hx).2.2 h).elim
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact ⟨⟨_,(readings x hx).1.mpr h,k⟩,rfl⟩
    · exact ⟨⟨_,(readings x hx).2.1.mpr h,p⟩,rfl⟩


/-! Controls from the analyses in Certified.ActionRelations. Expected
hosts precede independent lengthening, accent and vowel junction. -/

private def stamba : Input :=
  {strike with left.companion := .noun "stamba" .object, name := true, sense := .means}

private def upa : Input :=
  {strike with left.chain := [.upa], sense := .object, facts := [.proximity]}

theorem two_sources :
    run stamba = [⟨stamba.left,.ordinary,"ghan",['a'],['p']⟩,ghn stamba 'k'] ∧
    run upa = [ghn upa 'p'] ∧
    run {upa with sense := .means, facts := [.ghu,.proximity]} = [] := by
  decide

theorem killing_pair :
    run strike = [⟨{},.finalHighOnHost,"vadha",['a'],['p']⟩,
                  ⟨{},.ordinary,"ghan",['a'],['G','Y']⟩] := by
  decide

private def call (f : Fact) : Input :=
  {key := "hveñ", sounds := "hvā", left.chain := [.aa], facts := [f],
   name := true, sense := .locus}

theorem calling_sites :
    run (call .battle) = [⟨{chain := [.aa]},.ordinary,"hu",['a'],['p']⟩] ∧
    run (call .waterTrough) = [⟨{chain := [.aa]},.ordinary,"hau",['a'],['p']⟩] ∧
    run {call .waterTrough with left.chain := [.pra,.aa]} = [] ∧
    run {key := "hveñ",sounds := "hve"} = [⟨{},.ordinary,"hu",['a'],['p']⟩] := by
  decide

private def water : Input :=
  {key := "ḍudhāñ", sounds := "dhā", marks := ["ḍu"], name := true, sense := .locus,
   left.companion := .noun "jala" .object}

/-- The object alone suffices in this locus reading. In the combined
test both grounds hold but yield just one marked attachment. -/
theorem shared_ki :
    run water = [⟨water.left,.ordinary,"dhā",['i'],['k']⟩] ∧
    run {water with left.chain := [.antar]} =
      [⟨{water.left with chain := [.antar]},.ordinary,"dhā",['i'],['k']⟩] ∧
    run {water with left.companion := .noun "jala" .means} = [] ∧
    run {water with key := "dāp", sounds := "dā", marks := ["p"], facts := [.ghu]} = [] := by
  decide

theorem same_residue :
    run {key := "svap",sounds := "svap"} = [⟨{},.ordinary,"svap",['n','a'],['n']⟩] ∧
    run {key := "yāc",sounds := "yāc",gender := .fem} =
      [⟨{},.ordinary,"yāc",['n','a'],['N']⟩] ∧
    run {key := "yāc",sounds := "yāc"} = [] := by
  decide

theorem marked_roots :
    run {key := "vap",sounds := "vap",marks := ["ḍu"]} =
      [⟨{},.ordinary,"vap",['t','r','i'],['k']⟩] ∧
    run {key := "vep",sounds := "vep",marks := ["ṭu","ṛ"]} =
      [⟨{},.ordinary,"vep",['a','T','u'],['c']⟩] := by
  decide

end Panini.Whole.RelationGrants
