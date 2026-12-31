import Panini.Whole.Descendant
import Panini.Whole.RegionClan
import Panini.Certified.RegionalUsage

/-!
# Which patronymic survives the regional comparison?

Take the derived, non-deferred branch of 4.1.82. The source comes with the
case/dependency and rank history of Descendant. A history is outermost
first and its first layer here is still visible. We read the immediate
affix and gotra status from that same layer. A separate non-patronymic
aṇ is possible on a primary source. Other inputs are lexical identity,
the analysis before retroflexion, segmented sounds, technical vṛddha,
artisan meaning, community and independent evidence of usage.

Within this comparison the ordinary candidates are the actual winners of
Descendant before loss. Sauvīra 150 supersedes e.g. naḍādi phak. Specific
phiñ of 154–156 displaces iñ, with the independent artisan ṇya retained
on the karmāra reading (our scope for that overlap). The 157 competition
removes *occupational* iñ only. Vākinādi have obligatory kuk on taking
the northern route, putra optional kuk only on the 157 route. Eastern
phin is additional and its independent evidence must fit the ungraded
host. The names of teachers do not require geographical input.

Sources, Kāśikā and Nyāsa on the alternatives and their scope
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.150.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.152.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.153.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.155.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.156.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.157.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.158.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.159.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.160.htm

Assume coherent analyses and no other applicable grants, especially
no feminine-source default or separate territorial reading in this
comparison. We exclude laṅkā and direct kuru, admitting Kuru as an
upstream source in the final construction. The reference relation is
also defined on artificial collisions for testing the stated precedence.
No supplements, further luk, grade, accent or surface forms are inferred.
-/

namespace Panini.Whole.TradeDescent
open Certified
open Lineage (Form Site Profession)
open FamilyNames (Eligible Descent)

def spelling : Batch.B068.Affix → String
  | .«aṇ» => "aṇ"
  | .«iñ» => "iñ"
  | .«añ» => "añ"
  | .«yañ» => "yañ"
  | .phak => "phak"
  | .«phiñ» => "phiñ"
  | .«cphañ» => "cphañ"
  | .«phañ» => "phañ"
  | .«ḍhak» => "ḍhak"

def project (a : Descendant.Form) : Form := (a.1, spelling a.2)

structure Request where
  naming : Descendant.Request
  sounds : List Lineage.Sound := []
  shape : Lineage.Structure := .single
  otherAn : Bool := false
  artisan : Bool := false
  sauvira : Bool := false
  ksatriya : Bool := false
  vrddha : Bool := false
  usage : RegionalUsage.Corpus := {}
  plain : String := ""

def site (x : Request) : Site :=
  let f := x.naming.family
  { frame := f.toFrame, sounds := x.sounds, shape := x.shape, worker := x.artisan,
    sauvira := x.sauvira, ksatriya := x.ksatriya, vrddha := x.vrddha,
    gotra := (f.history.head?.map FamilyNames.Layer.grade == some .gotra),
    origin := match f.history.head? with
      | some ⟨_,.known a⟩ => .patronymic (spelling a)
      | some ⟨_,.other a⟩ => .patronymic a
      | none => if x.otherAn then .other "aṇ" else .simple }

def Domain (x : Request) :=
  Eligible x.naming.family ∧ (site x).frame.stem ≠ "laṅkā" ∧ (site x).frame.stem ≠ "kuru"

def valid (x : Request) :=
  Descendant.authorized x.naming.family && (site x).frame.stem != "laṅkā" &&
    (site x).frame.stem != "kuru"

theorem valid_iff (x : Request) : valid x = true ↔ Domain x := by
  simp [valid,Domain,Descendant.authorized_iff,and_assoc]

/-! ## Ordinary and special grants at the same occurrence -/

def Standard (x : Request) (f : Form) :=
  ∃ a, Descendant.Wins x.naming a ∧ project a = f

def Special (s : Site) (f : Form) : Prop :=
  (f.1 = s.frame.stem ∧ (s.frame.stem = "phāṇṭāhṛti" ∨ s.frame.stem = "mimata") ∧
    s.sauvira = true ∧ (f.2 = "phiñ" ∨ f.2 = "ṇa")) ∨
  Lineage.TikaSpec s f ∨
  ((s.frame.stem = "kosala" ∧ f = ("kausalya","phiñ")) ∨
    (s.frame.stem = "karmāra" ∧ f = ("kārmārya","phiñ"))) ∨
  (f.1 = s.frame.stem ∧ Lineage.Two s.sounds ∧
    (s.origin = .patronymic "aṇ" ∨ s.origin = .other "aṇ") ∧ f.2 = "phiñ")

def Trade (s : Site) (f : Form) := f.1 = s.frame.stem ∧ Lineage.CraftSpec s f.2

def Before (x : Request) (f : Form) : Prop :=
  let s := site x
  Special s f ∨ (Profession s ∧ f = (s.frame.stem,"ṇya")) ∨
    (¬(∃ a, Special s a) ∧ (Trade s f ∨ (¬Profession s ∧ Standard x f)))

def special (s : Site) :=
  Lineage.attach Lineage.twoSources s ++ Lineage.tikaGrant s ++
    Lineage.primary s ++ Lineage.attach Lineage.twoAn s

def workers (s : Site) :=
  Lineage.attach (fun t => Lineage.whenTrue (Lineage.profession t) ["ṇya"]) s

def trades (s : Site) := Lineage.attach Lineage.crafts s

def backup (xs ys : List Form) := if xs.isEmpty then ys else xs

private theorem backup_iff (xs ys : List Form) (f : Form) :
    f ∈ backup xs ys ↔ f ∈ xs ∨ (¬∃ b, b ∈ xs) ∧ f ∈ ys := by
  cases xs <;> simp [backup]

def before (x : Request) :=
  let s := site x
  let specific := special s
  if specific.isEmpty then
    backup (trades s) ((Descendant.select x.naming).map project)
  else specific ++ workers s

private theorem plan (s : Site) (d : Descent s.frame) (p : Lineage.Plan) (f : Form) :
    f ∈ p s ↔ Lineage.run p ⟨s,s.frame.source,f⟩ = true := by
  simp [Lineage.run,Lineage.generate,FamilyNames.related_iff,d]

private theorem grants (s : Site) (d : Descent s.frame) (p : Lineage.Choices) (f : Form) :
    f ∈ Lineage.attach p s ↔ Lineage.offer p ⟨s,s.frame.source,f⟩ = true :=
  plan s d _ _

theorem special_iff (s : Site) (d : Descent s.frame) (f : Form) :
    f ∈ special s ↔ Special s f := by
  simp only [special,List.mem_append,grants s d,plan s d,Lineage.exactTwoSources.iff_spec,
    Lineage.exactTika.iff_spec,Lineage.exactPrimary.iff_spec,Lineage.exactTwoAn.iff_spec,
    Lineage.Grant,Lineage.Permits,d,Special,true_and,or_assoc]

theorem workers_iff (s : Site) (d : Descent s.frame) (f : Form) :
    f ∈ workers s ↔ Profession s ∧ f = (s.frame.stem,"ṇya") := by
  cases f
  simp only [workers,grants s d,Lineage.exactProfession.iff_spec,
    Lineage.Grant,Lineage.Permits,d,true_and,Prod.mk.injEq]
  exact and_left_comm

theorem trades_iff (s : Site) (d : Descent s.frame) (f : Form) :
    f ∈ trades s ↔ Trade s f := by
  simp only [trades,grants s d,Lineage.exactCrafts.iff_spec,
    Lineage.Grant,Lineage.Permits,d,true_and,Trade]

private theorem trade_any (s : Site) : (∃ a, Trade s a) ↔ Profession s := by
  constructor
  · rintro ⟨_,_,p,_⟩
    exact p
  · intro p
    exact ⟨(s.frame.stem,"ṇya"),rfl,p,.inl rfl⟩

theorem before_iff (x : Request) (h : Domain x) (f : Form) :
    f ∈ before x ↔ Before x f := by
  have d : Descent (site x).frame := h.1.1
  have empty : (special (site x)).isEmpty = true ↔ ¬∃ a, Special (site x) a := by
    simp only [← special_iff (site x) d]
    cases special (site x) <;> simp
  have standard : f ∈ (Descendant.select x.naming).map project ↔ Standard x f := by
    simp only [List.mem_map,Descendant.selected,h.1,true_and,Standard]
  simp only [before,Before]
  split
  · next e =>
    have none := empty.mp e
    have absent : ¬ Special (site x) f := fun a => none ⟨_,a⟩
    simp only [backup_iff,trades_iff _ d,trade_any,standard,none,absent,
      false_or,not_false_eq_true,true_and]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨p,rfl⟩ | a)
    · exact .inl ⟨rfl,p,.inl rfl⟩
    · exact a
  · next e =>
    have present : ¬¬∃ a, Special (site x) a := mt empty.mpr e
    simp only [List.mem_append,special_iff _ d,workers_iff _ d,present,false_and,or_false]

theorem initial_progress (x : Request) (h : Domain x) : ∃ f, Before x f := by
  by_cases a : ∃ f, Special (site x) f
  · obtain ⟨f,b⟩ := a
    exact ⟨f,.inl b⟩
  by_cases p : Profession (site x)
  · exact ⟨_ , .inr (.inl ⟨p,rfl⟩)⟩
  obtain ⟨b,w⟩ := Descendant.progress x.naming h.1
  exact ⟨project b, .inr (.inr ⟨a,.inr ⟨p,b,w,rfl⟩⟩)⟩

/-! ## Carry the competing grounds through the northern choice -/

def Vakin (s : Site) :=
  s.frame.stem ∈ Lineage.ordinaryKuk ∨ s.frame.stem = "carmin" ∨ s.frame.stem = "varmin"

def Active (s : Site) := s.vrddha = true ∧ s.gotra = false

def edited (s : Site) : Form :=
  let k := s.frame.stem
  (if k = "carmin" then "carmik" else if k = "varmin" then "varmik" else k ++ "k","phiñ")

def plainPhi (s : Site) : Form := (s.frame.stem,"phiñ")
def extra (s : Site) : Form := (s.frame.stem ++ "k","phiñ")

def Contest (x : Request) (f : Form) :=
  f = plainPhi (site x) ∨ (Before x f ∧ (Profession (site x) → f.2 ≠ "iñ"))

def Northern (x : Request) (f : Form) : Prop :=
  let s := site x
  (Vakin s ∧ (f = edited s ∨ Before x f)) ∨
    (¬Vakin s ∧
      ((Active s ∧ ((Lineage.terminal s "putra" ∧ f = extra s) ∨ Contest x f)) ∨
       (¬Active s ∧ Before x f)))

def test (s : Site) (f : Form) : Lineage.Query := ⟨s,s.frame.source,f⟩

def contest (x : Request) :=
  let s := site x
  let xs := before x
  (xs.insert (plainPhi s)).filter fun f => Lineage.north ⟨test s f,xs⟩

def northern (x : Request) :=
  let s := site x
  let xs := before x
  if Lineage.northernKuk ⟨test s (edited s),xs⟩ then edited s :: xs
  else if Lineage.north ⟨test s (plainPhi s),xs⟩ then
    (if Lineage.run Lineage.putra (test s (extra s)) then [extra s] else []) ++ contest x
  else xs

private theorem vakin_iff (s : Site) (d : Descent s.frame) (xs : List Form) :
    Lineage.northernKuk ⟨test s (edited s),xs⟩ = true ↔ Vakin s := by
  rw [Lineage.exactVakina.iff_spec]
  by_cases c : s.frame.stem = "carmin" <;> by_cases v : s.frame.stem = "varmin" <;>
    simp [Lineage.NorthernKukSpec,Lineage.Permits,test,d,Vakin,edited,c,v]

private theorem active_iff (s : Site) (d : Descent s.frame) (xs : List Form) :
    Lineage.north ⟨test s (plainPhi s),xs⟩ = true ↔ Active s := by
  simp [Lineage.exactNorth.iff_spec,Lineage.NorthSpec,Lineage.Permits,
    test,d,plainPhi,Active]

private theorem putra_iff (s : Site) (d : Descent s.frame) (a : Active s) :
    Lineage.run Lineage.putra (test s (extra s)) = true ↔ Lineage.terminal s "putra" := by
  simp [Lineage.exactSon.iff_spec,Lineage.Permits,Lineage.PutraSpec,test,d,a.1,a.2,extra]

/-- No gratuitous ṇya candidate is added to the pool. Recover it from
the actual prior list when the northern rule mentions it independently. -/
theorem contest_iff (x : Request) (h : Domain x) (a : Active (site x)) (f : Form) :
    f ∈ contest x ↔ Contest x f := by
  have d : Descent (site x).frame := h.1.1
  simp only [contest,List.mem_filter,List.mem_insert_iff,before_iff x h,
    Lineage.exactNorth.iff_spec,Lineage.NorthSpec,Lineage.Permits,test,d,a.1,a.2,
    true_and,Contest,plainPhi]
  constructor
  · rintro ⟨_,p | ⟨prof,b,c⟩ | alt⟩
    · exact .inl (Prod.ext p.1 p.2)
    · exact .inr ⟨.inr (.inl ⟨prof,Prod.ext b c⟩),by simp [c]⟩
    · exact .inr alt
  · rintro (rfl | alt)
    · exact ⟨.inl rfl,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.inr alt.1,.inr (.inr alt)⟩

theorem northern_iff (x : Request) (h : Domain x) (f : Form) :
    f ∈ northern x ↔ Northern x f := by
  have d : Descent (site x).frame := h.1.1
  simp only [northern,Northern]
  by_cases v : Vakin (site x)
  · simp [v,(vakin_iff _ d (before x)).mpr v,before_iff x h]
  rw [if_neg (mt (vakin_iff _ d (before x)).mp v)]
  by_cases a : Active (site x)
  · rw [if_pos ((active_iff _ d _).mpr a)]
    by_cases p : Lineage.terminal (site x) "putra" <;>
      simp [v,a,putra_iff _ d a,p,contest_iff x h a]
  · rw [if_neg (mt (active_iff _ d _).mp a)]
    simp [v,a,before_iff x h]

theorem northern_progress (x : Request) (h : Domain x) : ∃ f, Northern x f := by
  by_cases v : Vakin (site x)
  · exact ⟨_,.inl ⟨v,.inl rfl⟩⟩
  by_cases a : Active (site x)
  · exact ⟨_,.inr ⟨v,.inl ⟨a,.inr (.inl rfl)⟩⟩⟩
  obtain ⟨f,b⟩ := initial_progress x h
  exact ⟨f,.inr ⟨v,.inr ⟨a,b⟩⟩⟩

/-! ## Eastern usage with an independently calculated prior list -/

def Attested (x : Request) :=
  let k := (site x).frame.stem
  (site x).vrddha = false ∧ k ≠ "dakṣa" ∧ k ≠ "plakṣa" ∧
    (k = "glucuka" ∨ k = "ahicumbaka" ∨ k = "mlucuka" ∨
     RegionalUsage.Evidence x.usage k .offspring x.plain "āyani")

def eastern (x : Request) (f : Form) : RegionalUsage.Eastern.Question :=
  let s := site x
  ⟨s.frame,s.vrddha,x.usage,x.plain,northern x,(s.frame.source,f)⟩

def easternMenu (x : Request) :=
  let s := site x
  (RegionalUsage.Eastern.choices (eastern x (s.frame.stem,"phin"))).map Prod.snd

def Licensed (x : Request) (f : Form) :=
  Northern x f ∨ Attested x ∧ f = ((site x).frame.stem,"phin")

def candidates (x : Request) := backup (easternMenu x) (northern x)

private theorem mapped (x : Request) (f : Form) :
    f ∈ easternMenu x ↔ RegionalUsage.Eastern.apply (eastern x f) = true := by
  simp only [easternMenu,RegionalUsage.Eastern.apply,RegionalUsage.Eastern.choices,eastern,
    RegionalUsage.Eastern.evidence,List.contains_iff_mem]
  split <;> simp

theorem eastern_iff (x : Request) (h : Domain x) (f : Form) :
    f ∈ easternMenu x ↔
      Attested x ∧ (f = ((site x).frame.stem,"phin") ∨ Northern x f) := by
  have d : Descent (site x).frame := h.1.1
  rw [mapped,RegionalUsage.Eastern.exactPhin.iff_spec]
  simp only [RegionalUsage.Eastern.Law,RegionalUsage.Eastern.Supported,eastern,Attested,d,
    northern_iff x h,true_and,and_assoc]

theorem candidates_iff (x : Request) (h : Domain x) (f : Form) :
    f ∈ candidates x ↔ Licensed x f := by
  have available : (∃ a, a ∈ easternMenu x) ↔ Attested x := by
    simp only [eastern_iff x h]
    exact ⟨fun ⟨_,t,_⟩ => t,fun t => ⟨_,t,.inl rfl⟩⟩
  rw [candidates,backup_iff,available,eastern_iff x h,northern_iff x h]
  by_cases e : Attested x <;> simp [e,Licensed,or_comm]

def run (x : Request) : List (Nat × Form) :=
  if valid x then (candidates x).map ((site x).frame.source,·) else []

def Award (x : Request) (i : Nat) (f : Form) :=
  Domain x ∧ i = (site x).frame.source ∧ Licensed x f

-- connects: Panini.Certified.Lineage | Panini.Certified.RegionalUsage | sound_complete | Feed the named, ordinary and competing occupational grounds through northern replacement and independent eastern usage at the same source.
theorem sound_complete (x : Request) (i : Nat) (f : Form) :
    (i,f) ∈ run x ↔ Award x i f := by
  by_cases h : Domain x
  · rw [run,if_pos ((valid_iff _).mpr h),List.mem_map]
    constructor
    · rintro ⟨a,m,e⟩
      obtain ⟨j,rfl⟩ := Prod.mk.inj e
      exact ⟨h,j.symm,(candidates_iff _ h _).mp m⟩
    · rintro ⟨_,rfl,l⟩
      exact ⟨f,(candidates_iff _ h _).mpr l,rfl⟩
  · simp [run,valid_iff,h,Award]

theorem progress (x : Request) : Domain x ↔ ∃ i f, Award x i f := by
  constructor
  · intro h
    obtain ⟨f,t⟩ := northern_progress x h
    exact ⟨_,f,h,rfl,.inl t⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Request Nat Form := ⟨Domain,Award,run,sound_complete,progress⟩

theorem productive (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem forms (x : Request) (f : Form) :
    f ∈ grammar.outputs x ↔ Domain x ∧ Licensed x f := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,d,_,l⟩ => ⟨d,l⟩,fun ⟨d,l⟩ => ⟨_,d,rfl,l⟩⟩

/-- On every earlier base b, characterize which iñ proposals survive.
No hypothesis about eastern attestation is needed for this projection. -/
theorem surviving_in (x : Request) (b : String) :
    (b,"iñ") ∈ grammar.outputs x ↔
      Domain x ∧ Before x (b,"iñ") ∧
        (Vakin (site x) ∨ ¬Active (site x) ∨ ¬Profession (site x)) := by
  rw [forms]
  by_cases v : Vakin (site x) <;> by_cases a : Active (site x) <;>
    simp +decide [Licensed,Northern,Contest,edited,extra,plainPhi,v,a]

/-! Every list is produced by structural finite traversals. Bound the
ordinary search, then each extra fan-out independently of corpus size. -/
private theorem inserted {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    (xs.insert a).length ≤ xs.length + 1 := by
  by_cases h : a ∈ xs
  · rw [List.length_insert_of_mem h]
    omega
  · rw [List.length_insert_of_not_mem h]
    exact Nat.le_refl _

private theorem prefer_bound {α : Type} {xs ys : List α} {n : Nat}
    (x : xs.length ≤ n) (y : ys.length ≤ n) :
    (if xs.isEmpty then ys else xs).length ≤ n := by
  split <;> assumption

private theorem standard_bound (x : Descendant.Request) :
    (Descendant.select x).length ≤ 6 := by
  have r : (Descendant.rankPool x.family.stem).length ≤ 6 := inserted _ _
  have b : (Descendant.namePool x.family.stem).length ≤ 4 := by
    unfold Descendant.namePool
    refine Nat.le_trans (inserted ..) (Nat.add_le_add_right ?_ 1)
    exact inserted _ _
  unfold Descendant.select
  split
  · exact prefer_bound (Nat.le_trans (List.length_filter_le ..) r)
      (prefer_bound (Nat.le_trans (List.length_filter_le ..) (Nat.le_trans b (by decide))) (by simp))
  · simp

private theorem conditional (b : Bool) (l : List String) :
    (Lineage.whenTrue b l).length ≤ l.length := by cases b <;> simp [Lineage.whenTrue]

private theorem special_bound (s : Site) : (special s).length ≤ 7 := by
  have u (ks : List String) (e : String → String) :
      (Lineage.update ks e "phiñ" s).length ≤ 1 := by
    unfold Lineage.update
    dsimp only
    split <;> simp
  have a : (Lineage.attach Lineage.twoSources s).length ≤ 2 := by
    rw [Lineage.attach,List.length_map]
    exact conditional _ _
  have b : (Lineage.tikaGrant s).length ≤ 2 := by
    simp only [Lineage.tikaGrant,List.length_append]
    exact Nat.add_le_add (u ..) (u ..)
  have c : (Lineage.primary s).length ≤ 2 := List.length_filterMap_le _ _
  have d : (Lineage.attach Lineage.twoAn s).length ≤ 1 := by
    rw [Lineage.attach,List.length_map]
    exact conditional _ _
  simp only [special,List.length_append]
  omega

theorem before_bound (x : Request) : (before x).length ≤ 8 := by
  have w : (workers (site x)).length ≤ 1 := by
    rw [workers,Lineage.attach,List.length_map]
    exact conditional _ _
  have c : (trades (site x)).length ≤ 2 := by
    rw [trades,Lineage.attach,List.length_map]
    exact conditional _ _
  simp only [before]
  split
  · apply prefer_bound (Nat.le_trans c (by decide))
    rw [List.length_map]
    exact Nat.le_trans (standard_bound _) (by decide)
  · rw [List.length_append]
    exact Nat.add_le_add (special_bound _) w

theorem northern_bound (x : Request) : (northern x).length ≤ 10 := by
  have h := before_bound x
  have b : (contest x).length ≤ (before x).length + 1 :=
    Nat.le_trans (List.length_filter_le ..) (inserted ..)
  simp only [northern]
  split
  · rw [List.length_cons]
    omega
  split
  · rw [List.length_append]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  · omega

theorem bound (x : Request) : (grammar.run x).length ≤ 11 := by
  have h := northern_bound x
  have e : (easternMenu x).length ≤ 11 := by
    simp only [easternMenu,RegionalUsage.Eastern.choices,eastern,List.length_map]
    split <;> simp only [List.length_cons,List.length_map,List.length_nil] <;> omega
  change (run x).length ≤ 11
  unfold run
  split
  · rw [List.length_map]
    exact prefer_bound e (Nat.le_trans h (by decide))
  · simp

/-! ## A Kuru head becomes the next source

The two earlier grants sound the same. Only a retained ṇya enters this
particular continuation. Read the first result as a gotra, with the
intervening citation normalized to kauravya as in Kāśikā 4.1.154.
The new young-descendant frame uses local indices 1 and 2. Its source
is linked back to the original head in the output. No king or lost
suffix is passed through this reading. Stop before 2.4.58.
-/

def younger (l : Lineage.Label) : Request :=
  { naming := {family := {stem := "kauravya", grade := .young, history := [⟨.gotra,.other "ṇya"⟩]}},
    ksatriya := l == .tadraja, vrddha := true }

private theorem second (l : Lineage.Label) :
    grammar.outputs (younger l) =
      [("kauravya",if l = .tadraja then "phiñ" else "iñ")] := by
  cases l <;> rfl

abbrev History := (RegionClan.Event × RegionClan.Stage × Bool) × List String

def continueAt (x : RegionClan.Request) (r : History) : List (Nat × Form) :=
  let e := r.1.1
  if x.stem == "kuru" && x.site.frame.sense == .offspring && !r.1.2.2 && e.2.1 == "ṇya"
  then (grammar.outputs (younger e.2.2)).map (x.site.frame.head,·)
  else []

def succession (x : RegionClan.Request) :=
  (RegionClan.grammar.run x).flatMap (continueAt x)

def Live (x : RegionClan.Request) (g : RegionClan.Route) :=
  RegionClan.Wins x g ∧ ¬RegionClan.Drop x g

private theorem step (x : RegionClan.Request) (g : RegionClan.Route) (b : Bool)
    (out : List String) (i : Nat) (f : Form) :
    (i,f) ∈ continueAt x ((RegionClan.event x g,(x,g),b),out) ↔
      x.stem = "kuru" ∧ x.site.frame.sense = .offspring ∧ b = false ∧
      i = x.site.frame.head ∧
      ((g = .ordinary ∧ f = ("kauravya","iñ")) ∨
       (g = .kuru ∧ f = ("kauravya","phiñ"))) := by
  cases g <;>
    simp +decide [continueAt,RegionClan.event,RegionClan.suffix,second,and_assoc]

-- connects: Panini.Certified.Lineage | Panini.Certified.FamilyNames | kauravya | Transfer the retained Kuru grant to the next genitive. Only the territorial ṇya leads to tikādi phiñ, while general ṇya gives iñ.
theorem kauravya (x : RegionClan.Request) (i : Nat) (f : Form) :
    (i,f) ∈ succession x ↔
      x.stem = "kuru" ∧ x.site.frame.sense = .offspring ∧ i = x.site.frame.head ∧
      ((Live x .ordinary ∧ f = ("kauravya","iñ")) ∨
       (Live x .kuru ∧ f = ("kauravya","phiñ"))) := by
  rw [succession,List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨t,⟨y,g⟩,b⟩,out⟩,start,last⟩
    obtain ⟨ey,et,w,e⟩ := (RegionClan.trace ..).mp start
    subst y t
    obtain ⟨k,s,rfl,j,p⟩ := (step ..).mp last
    have keep : ¬RegionClan.Drop x g := by
      rcases e with ⟨bad,_⟩ | ⟨_,t,_⟩
      · contradiction
      · exact t
    refine ⟨k,s,j,?_⟩
    rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨⟨w,keep⟩,rfl⟩
    · exact .inr ⟨⟨w,keep⟩,rfl⟩
  · rintro ⟨k,s,j,p⟩
    have feed (g : RegionClan.Route) (l : Live x g)
        (u : (g = .ordinary ∧ f = ("kauravya","iñ")) ∨
             (g = .kuru ∧ f = ("kauravya","phiñ"))) :
        ∃ r ∈ RegionClan.grammar.run x, (i,f) ∈ continueAt x r :=
      ⟨((RegionClan.event x g,(x,g),false),RegionClan.full x g),
       (RegionClan.trace ..).mpr ⟨rfl,rfl,l.1,.inr ⟨rfl,l.2,rfl⟩⟩,
       (step ..).mpr ⟨k,s,rfl,j,u⟩⟩
    rcases p with ⟨l,t⟩ | ⟨l,t⟩
    · exact feed _ l (.inl ⟨rfl,t⟩)
    · exact feed _ l (.inr ⟨rfl,t⟩)

theorem succession_progress (x : RegionClan.Request) :
    (∃ i f, (i,f) ∈ succession x) ↔ x.stem = "kuru" ∧
      x.site.frame.sense = .offspring ∧ (Live x .ordinary ∨ Live x .kuru) := by
  simp only [kauravya]
  constructor
  · rintro ⟨_,_,k,s,_,p⟩
    exact ⟨k,s,p.imp And.left And.left⟩
  · rintro ⟨k,s,l|l⟩
    · exact ⟨_,_,k,s,rfl,.inl ⟨l,rfl⟩⟩
    · exact ⟨_,_,k,s,rfl,.inr ⟨l,rfl⟩⟩

theorem succession_bound (x : RegionClan.Request) : (succession x).length ≤ 1 := by
  have h := RegionClan.bound x
  unfold succession
  generalize RegionClan.grammar.run x = rs at h ⊢
  cases rs with
  | nil => simp
  | cons r rs =>
    have c : rs = [] := by simpa using h
    subst rs
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,continueAt,second]
    split <;> simp

/-! ## Worked contrasts at the marked boundary -/

private def sample (k : String) : Request := {naming := {family := {stem := k}}}

private def mimata : Request :=
  {naming := {family := {stem := "mimata",grade := .gotra}},sauvira := true}

private def phanta : Request :=
  {naming := {family := {stem := "phāṇṭāhṛti",grade := .young,history := [⟨.gotra,.known .«iñ»⟩]}},
   vrddha := true,sauvira := true}

example : grammar.outputs mimata = [("mimata","ṇa"),("mimata","phiñ")] ∧
    grammar.outputs {mimata with sauvira := false} = [("mimata","phak")] ∧
    grammar.outputs phanta = [("phāṇṭāhṛti","ṇa"),("phāṇṭāhṛti","phiñ")] ∧
    grammar.outputs {phanta with sauvira := false} = [("phāṇṭāhṛti","phak")] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def barber := {sample "nāpita" with artisan := true,vrddha := true}

example : before barber = [("nāpita","ṇya"),("nāpita","iñ")] ∧
    grammar.outputs barber = [("nāpita","phiñ"),("nāpita","ṇya")] ∧
    grammar.outputs {sample "āmragupta" with vrddha := true} =
      [("āmragupta","phiñ"),("āmragupta","iñ")] ∧
    grammar.outputs {sample "takṣan" with artisan := true} =
      [("takṣan","ṇya"),("takṣan","aṇ")] := ⟨rfl,rfl,rfl,rfl⟩

example : grammar.outputs {sample "harisena" with shape := .compound "hari" "sena"} =
      [("harisena","ṇya"),("harisena","iñ")] ∧
    grammar.outputs (sample "harisena") = [("harisena","iñ")] ∧
    grammar.outputs (sample "kosala") = [("kausalya","phiñ")] ∧
    grammar.outputs {sample "karmāra" with artisan := true} =
      [("kārmārya","phiñ"),("karmāra","ṇya")] := ⟨rfl,rfl,rfl,rfl⟩

private def kartra : Request :=
  {sample "kārtra" with
    otherAn := true, vrddha := true,
    sounds := [.consonant "k",.vowel "ā",.consonant "r",.consonant "t",.consonant "r",.vowel "a"]}

example : grammar.outputs kartra = [("kārtra","phiñ")] ∧
    grammar.outputs {kartra with otherAn := false} = [("kārtra","phiñ"),("kārtra","iñ")] :=
  ⟨rfl,rfl⟩

private def putra := {sample "gārgīputra" with vrddha := true,shape := .compound "gārgī" "putra"}

example : grammar.outputs {sample "vākina" with vrddha := true} =
      [("vākinak","phiñ"),("vākina","iñ")] ∧
    grammar.outputs (sample "carmin") = [("carmik","phiñ"),("carmin","aṇ")] ∧
    grammar.outputs putra =
      [("gārgīputrak","phiñ"),("gārgīputra","phiñ"),("gārgīputra","iñ")] ∧
    grammar.outputs {putra with vrddha := false} = [("gārgīputra","iñ")] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def graded := {sample "tika" with
  plain := "tik", usage := ⟨"clan",[⟨"tika",.offspring,"clan","taik","taikāyani"⟩]⟩}

example : grammar.outputs (sample "glucuka") = [("glucuka","phin"),("glucuka","iñ")] ∧
    grammar.outputs graded = [("tika","phiñ")] ∧
    grammar.outputs (sample "dakṣa") = [("dakṣa","iñ")] ∧
    grammar.outputs {naming := {family := {stem := "glucuka",governor := 7}}} = [] ∧
    grammar.outputs {naming := {family := {stem := "mimata",grade := .young}}, sauvira := true} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def kuru (warrior : Bool) : RegionClan.Request :=
  {site := {
    frame := {stem := "kuru"}, ksatriya := warrior,
    sounds := [.consonant "k",.vowel "u",.consonant "r",.vowel "u"]},landNames := ["kuru"]}

example : succession (kuru true) = [(2,"kauravya","phiñ")] ∧
    succession (kuru false) = [(2,"kauravya","iñ")] ∧
    succession {kuru true with number := 3} = [] ∧
    succession {kuru true with number := 3,counted := 3} = [(2,"kauravya","phiñ")] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.TradeDescent
