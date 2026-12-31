import Panini.Whole.ChargeJoin
import Panini.Whole.Residual
import Panini.Certified.Sandhi

/-!
# A horse as customary payment and as the object of supervision

Kāśikā 6.2.65 illustrates yājñikāśva and mātulāśva. Its hārin
receives the item, and a local custom must prescribe that item.
The Nyāsa explicitly takes these as genitives. The ṛṇa construction
of the project's 2.1.43 requires a yat-final head. Neither that nor
the separately illustrated locative tax names describe these horses.
At 6.2.67 the Kāśikā gives aśvādhyakṣa twice. The Nyāsa explains
the genitive, the prior mandatory assignment for yukta, and the
return to compound-final high on declining the option. Thus aśva
changes sides. Its first vowel participates in fusion in one direction
and can carry the resulting high in the other.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.67.htm

Only the compound branch of ordinary genitive dependence with a
nominative head. Assume distinct referents, no other special genitive
or accent conditions, regular internal ending loss, close contact,
and these three lexical readings. The occurrence graph describes the
nominal construal, distinct from the gift records. The practice list
specifies which communities prescribe a horse for which recipient
class on which occasion. Both lists and the lexical senses are data.
No separate assertion about actual customs or a free paraphrase.
The noncustomary possessives are predictions under these assumptions.

We reuse ChargeJoin's slot constructors and GodsTone's final-high
verification. No artisan, upapada, aṇ, royal, locative or haraṇa
examples. Both tones here concern the primary tier, before dependent
svarita, fresh inflection or recitation. The spelling is SLP1.
-/
namespace Panini.Whole.DueTone
open Batch Certified
open B132 (acute Pattern nuclei)
open CompoundPitch (Boundary score)

inductive Person where
  | priest | uncle | supervisor
  deriving DecidableEq

structure Gift where
  item : Nat
  recipient : Nat
  occasion : Nat

structure Input where
  person : Person
  human : Nat
  horse : Nat
  links : Residual.Edges
  principal : List CaseOptions.Content := [.stem,.number]
  gifts : List Gift := []
  community : Nat := 0
  customs : List (Nat × Nat × Person) := []
  close : Bool := true

/-- Choose the reading's subordinate and governor from the two
occurrences. The graph still has to license that very direction. -/
def dep (i : Input) := if i.person == .supervisor then i.horse else i.human
def gov (i : Input) := if i.person == .supervisor then i.human else i.horse

section
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

def mount : B163.Stem := [a,«ś»,v,a]
def humanStem : Person → B163.Stem
  | .priest => [y,.aa,j,«ñ»,i,k,a]
  | .uncle => [m,.aa,t,u,l,a]
  | .supervisor => [a,dh,y,a,k,«ṣ»,a]
end

def members (r : Person) : B163.Stem × B163.Stem :=
  if r == .supervisor then (mount,humanStem r) else (humanStem r,mount)

def pair (i : Input) : GodsTone.Pair :=
  ⟨ChargeJoin.leftPart ⟨dep i,(members i.person).1,15,0,0,0⟩,
   ChargeJoin.rightPart ⟨gov i,(members i.person).2,0,0,1,1⟩⟩

def gen (i : Input) : CompoundLimits.Gen :=
  {pair :=
    ⟨⟨dep i,(pair i).x.key,
        if Residual.genitive i.links (dep i) (gov i) .sg then some .gen else none⟩,
     ⟨gov i,(pair i).y.key,if Residual.plain i.principal .sg then some .nom else none⟩,
     i.links.map fun e => (e.2,e.1.head)⟩}

def form (i : Input) :=
  (GenitiveJoin.plans (gen i)).contains (GenitiveJoin.joined (gen i))

def Connected (i : Input) :=
  dep i ≠ gov i ∧ Residual.Connects i.links (dep i) (gov i) ∧
    Residual.Intrinsic i.principal

-- connects: Panini.Whole.Residual | Panini.Whole.GenitiveJoin | form_iff | A single directed nominal dependency licenses the subordinate's genitive and supports the very same ordered tatpuruṣa proposal.
theorem form_iff (i : Input) : form i = true ↔ Connected i := by
  have clear : ¬ GenitiveJoin.Barred (gen i) := by
    simp [GenitiveJoin.Barred,CompoundLimits.Restricted,GenitiveJoin.Present,
      GenitiveJoin.Place,gen]
  have free : ¬ GenitiveJoin.Withheld (gen i) := by
    simp [GenitiveJoin.Withheld,gen]
  rw [form,List.contains_iff_mem,GenitiveJoin.join_iff]
  simp only [clear,free,not_false_eq_true,or_true,and_true]
  have g : (gen i).pair.x.vibhakti = some .gen ↔
      Residual.Connects i.links (dep i) (gov i) := by
    simp [gen,Residual.genitive_iff]
  have n : (∃ c, (gen i).pair.y.vibhakti = some c) ↔
      Residual.Intrinsic i.principal := by
    by_cases e : Residual.Intrinsic i.principal <;>
      simp [gen,Residual.plain_iff,e]
  constructor
  · rintro ⟨⟨d,_,hn,_⟩,hg⟩
    exact ⟨d,g.mp hg,n.mp hn⟩
  · rintro ⟨d,link,hn⟩
    refine ⟨⟨d,⟨_,g.mpr link⟩,n.mpr hn,.inl ?_⟩,g.mpr link⟩
    obtain ⟨e,belongs,head,_⟩ := link
    exact List.mem_map.mpr ⟨(e,dep i),belongs,congrArg (Prod.mk (dep i)) head⟩

theorem ordered_keys (i : Input) :
    (pair i).y.key = (if i.person = .supervisor then "adhyakṣa" else "aśva") ∧
    (pair i).x.id = dep i ∧ (pair i).y.id = gov i := by
  obtain ⟨r,_⟩ := i
  cases r <;> exact ⟨rfl,rfl,rfl⟩

theorem background (i : Input) :
    AccentRemainders.compound (GodsTone.background (pair i)) = true := by
  apply GodsTone.background_valid
  obtain ⟨r,_⟩ := i
  cases r <;> exact ⟨rfl,rfl⟩

/-! For the payee rule the *head* must be the item, and the
*dependent* its recipient. Test the norm on the matching record. -/

def receipts (i : Input) :=
  i.gifts.filter fun g =>
    g.item == (pair i).y.id && g.recipient == (pair i).x.id && g.item == i.horse

def established (i : Input) :=
  (receipts i).any fun g => i.customs.contains (i.community,g.occasion,i.person)

def Owed (i : Input) :=
  i.person ≠ .supervisor ∧ ∃ g ∈ i.gifts, g.item = i.horse ∧
    g.recipient = i.human ∧ (i.community,g.occasion,i.person) ∈ i.customs

theorem established_iff (i : Input) (c : Connected i) :
    established i = true ↔ Owed i := by
  have ids := (ordered_keys i).2
  simp only [established,List.any_eq_true,List.contains_iff_mem,receipts,List.mem_filter,
    ids.1,ids.2,Bool.and_eq_true,beq_iff_eq]
  by_cases s : i.person = .supervisor
  · have ne : i.horse ≠ i.human := by simpa [dep,gov,s] using c.1
    simp only [Owed,s,ne_eq,not_true_eq_false,false_and,iff_false]
    rintro ⟨g,⟨_,⟨⟨a,_⟩,b⟩⟩,_⟩
    exact ne (by simpa [gov,s] using b.symm.trans a)
  · simp [dep,gov,s,Owed,and_assoc,and_left_comm,and_comm]

def site (i : Input) : Boundary :=
  { (pair i).site with
    form := .genitive
    payee := !(receipts i).isEmpty
    customaryDue := established i
    uses := if (pair i).y.key == "adhyakṣa" then [.devoted] else [] }

/-- The inherited target is resolved at each proposal. Neither a
rule index nor a pitch instruction is a field of the input. -/
def target (n : Nat) : CompoundPitch.Accent :=
  if FurtherPitch.send FurtherPitch.initialHigh
      {toRule := n,result := [.initial,.udatta]} then .initial else .final

theorem inherited (n : Nat) (a : 64 < n) (b : n < 92) : target n = .initial := by
  unfold target
  rw [if_pos ((FurtherPitch.exactInitialHigh.iff_spec _).mpr
    ⟨rfl,rfl,.inl ⟨a,b,rfl⟩⟩)]

def due (i : Input) := CompoundPitch.applyPitch (target 65) false CompoundPitch.due
  ⟨site i,score (site i) .initial⟩

def engaged (i : Input) := CompoundPitch.applyPitch (target 66) false CompoundPitch.devoted
  ⟨site i,score (site i) .initial⟩

def option (i : Input) (a : CompoundPitch.Accent) :=
  CompoundPitch.applyPitch (target 67) true (CompoundPitch.endsWith ["adhyakṣa"])
    ⟨site i,score (site i) a⟩

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.CompoundPitch | due_iff | The inherited initial target is licensed precisely for a gift to this genitive recipient prescribed on that occasion.
theorem due_iff (i : Input) (c : Connected i) : due i = true ↔ Owed i := by
  rw [due,inherited 65 (by decide) (by decide),CompoundPitch.exactDue.iff_spec]
  have key : (site i).y.key ≠ "haraṇa" := by
    change (pair i).y.key ≠ _
    rw [(ordered_keys i).1]
    split <;> decide
  have paid (h : established i = true) : (site i).payee = true := by
    obtain ⟨g,hg,_⟩ := List.any_eq_true.mp h
    change (!(receipts i).isEmpty) = true
    cases e : receipts i <;> simp_all
  simp only [CompoundPitch.Assign,CompoundPitch.realizes_iff,and_true]
  exact ⟨fun h => (established_iff i c).mp h.2.1,fun h =>
    let a := (established_iff i c).mpr h
    ⟨.inr (paid a),a,key⟩⟩

theorem engaged_iff (i : Input) : engaged i = true ↔ i.person = .supervisor := by
  rw [engaged,inherited 66 (by decide) (by decide),CompoundPitch.exactDevoted.iff_spec]
  change ((CompoundPitch.Employment.devoted ∈ (site i).uses) ∧ _) ↔ _
  simp only [CompoundPitch.realizes_iff,and_true]
  change (.devoted ∈ (if (pair i).y.key == "adhyakṣa" then
    [CompoundPitch.Employment.devoted] else [])) ↔ _
  rw [(ordered_keys i).1]
  cases i.person <;> decide

theorem option_iff (i : Input) (a : CompoundPitch.Accent)
    (h : a = .initial ∨ a = .earlier) :
    option i a = true ↔ i.person = .supervisor := by
  rw [option,inherited 67 (by decide) (by decide),CompoundPitch.exactSupervisor.iff_spec]
  have k : (site i).y.key = "adhyakṣa" ↔ i.person = .supervisor := by
    change (pair i).y.key = _ ↔ _
    rw [(ordered_keys i).1]
    cases i.person <;> decide
  rcases h with rfl | rfl <;>
    simp only [CompoundPitch.Allow,k,CompoundPitch.realizes_iff,or_true,true_or,and_true]

inductive Peak where
  | first | last
  deriving DecidableEq

def earlier (i : Input) : List Peak :=
  if due i || engaged i then [.first] else [.last]

/-- In the optional case both profiles must have been licensed
by 67. Its fallback consults 6.1.223, not the mandate from 66. -/
def choices (i : Input) : List Peak :=
  if option i .initial && option i .earlier then [.first,.last] else earlier i

theorem choice_list (i : Input) (c : Connected i) :
    choices i = if i.person = .supervisor then [.first,.last] else
      if established i then [.first] else [.last] := by
  have o : (option i .initial && option i .earlier) = true ↔
      i.person = .supervisor := by
    rw [Bool.and_eq_true,option_iff i .initial (.inl rfl),
      option_iff i .earlier (.inr rfl),and_self]
  unfold choices
  by_cases e : i.person = .supervisor
  · rw [if_pos (o.mpr e),if_pos e]
  · rw [if_neg (mt o.mp e),if_neg e,earlier]
    have same : (due i || engaged i) = established i := by
      rw [Bool.eq_iff_iff,Bool.or_eq_true,due_iff i c,engaged_iff,established_iff i c]
      simp [e]
    rw [same]

theorem priority (i : Input) (s : i.person = .supervisor) :
    earlier i = [.first] ∧ choices i = [.first,.last] := by
  simp [earlier,choices,engaged_iff,option_iff i .initial (.inl rfl),
    option_iff i .earlier (.inr rfl),s]

def Permitted (i : Input) : Peak → Prop
  | .first => Owed i ∨ i.person = .supervisor
  | .last => ¬ Owed i

theorem choices_iff (i : Input) (c : Connected i) (m : Peak) :
    m ∈ choices i ↔ Permitted i m := by
  rw [choice_list i c]
  by_cases s : i.person = .supervisor
  · have n : ¬ Owed i := fun h => h.1 s
    cases m <;> simp [s,n,Permitted]
  · cases m <;> by_cases h : Owed i <;> simp [s,established_iff i c,h,Permitted]

/-! The two low contact vowels merge after choosing a primary contour. -/

def phoneme : Option B163.Phone → Sandhi.Letter
  | some (.listed x) => Sandhi.basic x
  | some .aa => Sandhi.aa
  | some .ii => Sandhi.ii
  | some .uu => Sandhi.uu
  | some .rr => Sandhi.rr
  | none => .accessory

def junction (i : Input) : Sandhi.Window :=
  let p := members i.person
  ⟨phoneme p.1.getLast?,phoneme p.2.head?,i.close,[Sandhi.aa]⟩

theorem fusion_iff (i : Input) : Sandhi.homogeneous (junction i) = true ↔ i.close = true := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  refine ⟨fun h => h.1, fun h => ⟨h,Sandhi.aa,?_,?_,rfl⟩⟩ <;>
    obtain ⟨r,_⟩ := i <;> cases r <;> exact .inl ⟨rfl,rfl⟩

def fused (r : Person) :=
  Grammar.Phonemes.slp ((members r).1.dropLast ++ [.aa] ++ (members r).2.tail)

/-- Independent spelling targets for the three stems. -/
def spelling : Person → String
  | .priest => "yAjYikASva"
  | .uncle => "mAtulASva"
  | .supervisor => "aSvADyakza"

theorem spells (r : Person) : fused r = spelling r ∧ nuclei (spelling r) = 4 := by
  cases r <;> exact ⟨rfl,rfl⟩

def unmerged (i : Input) (m : Peak) : Pattern :=
  (score (site i) (match m with
    | .first => .initial
    | .last => .earlier)).map GodsTone.lower

def cut (i : Input) := nuclei (pair i).x.slp

def contour (n : Nat) : Peak → Pattern
  | .first => acute 0 n
  | .last => acute n 0

/-- The optional prior is exactly the final-high background already
checked against the SLP1 string before contraction. -/
theorem prior (i : Input) :
    unmerged i .last = (GodsTone.background (pair i)).q.out ∧
    AccentRemainders.compound (GodsTone.background (pair i)) = true := by
  refine ⟨?_,background i⟩
  obtain ⟨r,_⟩ := i
  cases r <;> rfl

theorem low_pair (i : Input) (m : Peak) :
    (unmerged i m)[cut i - 1]? = some .low ∧
    (unmerged i m)[cut i]? = some .low := by
  obtain ⟨r,_⟩ := i
  cases r <;> cases m <;> exact ⟨rfl,rfl⟩

theorem collapse (i : Input) (m : Peak) :
    unmerged i m = contour 4 m ∧
    (unmerged i m).eraseIdx (cut i) = contour 3 m := by
  obtain ⟨r,_⟩ := i
  cases r <;> cases m <;> exact ⟨rfl,rfl⟩

abbrev Path := Peak × Pattern
abbrev Output := String × Pattern

def Domain (i : Input) := Connected i ∧ i.close = true

def emit (i : Input) (m : Peak) : Path × Output :=
  let p := unmerged i m
  ((m,p),fused i.person,p.eraseIdx (cut i))

def run (i : Input) : List (Path × Output) :=
  if form i && AccentRemainders.compound (GodsTone.background (pair i)) &&
      Sandhi.homogeneous (junction i) then
    (choices i).map (emit i)
  else []

def Allows (i : Input) (p : Path) (o : Output) :=
  Domain i ∧ Permitted i p.1 ∧ p.2 = contour 4 p.1 ∧
    o = (spelling i.person,contour 3 p.1)

theorem emit_eq (i : Input) (m : Peak) :
    emit i m = ((m,contour 4 m),spelling i.person,contour 3 m) := by
  unfold emit
  dsimp only
  rw [(collapse i m).2,(collapse i m).1,(spells i.person).1]

-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.CompoundPitch | run_iff | The direction of genitive dependence fixes whether the horse can be a customary payment or is the dependent before the supervisor.
-- connects: Panini.Whole.GodsTone | Panini.Certified.Sandhi | run_iff | A licensed final or initial high crosses a low plus low junction at the actual member boundary, retaining one primary peak on the contracted stem.
theorem run_iff (i : Input) (p : Path) (o : Output) :
    (p,o) ∈ run i ↔ Allows i p o := by
  rcases p with ⟨m,t⟩
  have gate : (form i && AccentRemainders.compound (GodsTone.background (pair i)) &&
      Sandhi.homogeneous (junction i)) = true ↔ Domain i := by
    simp only [Bool.and_eq_true,form_iff,background,and_true,fusion_iff,Domain]
  unfold run
  by_cases h : Domain i
  · rw [if_pos (gate.mpr h),List.mem_map]
    constructor
    · rintro ⟨k,hk,e⟩
      rw [emit_eq] at e
      obtain ⟨u,rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      exact ⟨h,(choices_iff i h.1 k).mp hk,rfl,rfl⟩
    · rintro ⟨_,hm,ht,ho⟩
      change t = contour 4 m at ht
      change o = (spelling i.person,contour 3 m) at ho
      subst t o
      exact ⟨m,(choices_iff i h.1 m).mpr hm,emit_eq i m⟩
  · rw [if_neg (mt gate.mp h)]
    simp [Allows,h]

theorem progress (i : Input) : Domain i ↔ ∃ p o, Allows i p o := by
  constructor
  · intro h
    by_cases e : Owed i
    · exact ⟨(.first,_),_,h,.inl e,rfl,rfl⟩
    · exact ⟨(.last,_),_,h,e,rfl,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Input Path Output where
  accepts := Domain
  allows := Allows
  run := run
  checked := run_iff
  progress := progress

theorem result_iff (i : Input) (w : String) (p : Pattern) :
    (w,p) ∈ grammar.outputs i ↔ Domain i ∧ w = spelling i.person ∧
      (((Owed i ∨ i.person = .supervisor) ∧ p = acute 0 3) ∨
       (¬ Owed i ∧ p = acute 3 0)) := by
  rw [Pass.realizes]
  change (∃ t, Allows i t (w,p)) ↔ _
  constructor
  · rintro ⟨⟨m,t⟩,h,k,_,e⟩
    obtain ⟨q,u⟩ := Prod.mk.inj e
    refine ⟨h,q,?_⟩
    cases m with
    | first => exact .inl ⟨k,u⟩
    | last => exact .inr ⟨k,u⟩
  · rintro ⟨h,rfl,(⟨k,rfl⟩ | ⟨k,rfl⟩)⟩
    · exact ⟨(.first,_),h,k,rfl,rfl⟩
    · exact ⟨(.last,_),h,k,rfl,rfl⟩

/-- No trace is needed to distinguish the optional supervisor reading
from both a compulsory gift and an ordinary possession. -/
theorem both_iff (i : Input) :
    ((spelling i.person,acute 0 3) ∈ grammar.outputs i ∧
     (spelling i.person,acute 3 0) ∈ grammar.outputs i) ↔
      Domain i ∧ i.person = .supervisor := by
  have a : acute 0 3 ≠ acute 3 0 := B132.different_sites (by decide)
  simp only [result_iff,a,Ne.symm a,and_false,or_false,false_or,and_true,true_and]
  constructor
  · rintro ⟨⟨d,j⟩,_,k⟩
    exact ⟨d,j.resolve_left k⟩
  · rintro ⟨d,s⟩
    exact ⟨⟨d,.inr s⟩,d,fun h => h.1 s⟩

/-- One case proposal, three accent tests and one junction.
All searches traverse finite input lists, with at most two traces. -/
theorem bounded (i : Input) : (run i).length ≤ 2 ∧ (grammar.outputs i).Nodup := by
  change (run i).length ≤ 2 ∧ ((run i).map Prod.snd).Nodup
  have a : contour 3 .first ≠ contour 3 .last := B132.different_sites (by decide)
  unfold run
  split
  · unfold choices
    split
    · simp [emit_eq,a]
    · unfold earlier
      split <;> simp
  · simp

def prescribed : Input :=
  {person := .priest,human := 7,horse := 9,
   links := [(⟨9,[.stem,.connection]⟩,7)],gifts := [⟨9,7,13⟩],
   community := 21,customs := [(21,13,.priest)]}

def supervision : Input :=
  {person := .supervisor,human := 7,horse := 9,links := [(⟨7,[.connection]⟩,9)]}

theorem examples :
    grammar.outputs prescribed = [("yAjYikASva",acute 0 3)] ∧
    grammar.outputs {prescribed with person := .uncle,customs := [(21,13,.uncle)]} =
      [("mAtulASva",acute 0 3)] ∧
    grammar.outputs supervision = [("aSvADyakza",acute 0 3),("aSvADyakza",acute 3 0)] := by
  exact ⟨by decide,by decide,by decide⟩

theorem controls :
    grammar.outputs {prescribed with customs := [(22,13,.priest)]} =
      [("yAjYikASva",acute 3 0)] ∧
    grammar.outputs {prescribed with gifts := [⟨9,7,12⟩,⟨9,8,13⟩]} =
      [("yAjYikASva",acute 3 0)] ∧
    run {supervision with links := prescribed.links} = [] ∧
    run {prescribed with links := [(⟨9,[.connection,.direct .agent]⟩,7)]} = [] ∧
    run {prescribed with principal := [.connection]} = [] ∧
    run {supervision with close := false} = [] := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

end Panini.Whole.DueTone
