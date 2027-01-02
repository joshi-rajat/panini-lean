import Panini.Whole.RelationSuffix
import Panini.Certified.NominalUsage
import Panini.Certified.VrddhiBases
import Panini.Certified.ConsonantChoice

/-!
# Two different kinds of evidence in feminine derivation

For one analyzed dhātu and reading, keep full dictionary headwords separate
from observations with feminine formation undone. At 3.3.104 a dictionary
entry has to support the root, meaning, participants and companions. The
productive ṣit route needs no quotation. At 3.3.108 a normalized observation
must exhibit the entire radical plus aka and identify the head itself as
the illness. Both collections can be extended independently.

The local comparison is against ordinary ktin (3.3.94). As in B054.contextual
and Certified.NominalUsage, the special disease use replaces the prior offers.
In its absence the aṅ exception takes precedence over that default. Other
competitors, independent lexical formations, dialogue, accent and inflection
are outside this comparison. The fallback reports the state of the supplied
collections. Further observations can establish a more specific grant.

Use the marker parsing and glide replacement of Whole.RelationSuffix. In the
disease arm, the supplied radical already includes host phonology and all
left members up to the suffix boundary, as in Certified.NominalUsage. We
continue through direct ṭāp and the pre-k change, without a sup or intervening
gap. In a second application we contrast bhidā and chidā with bhitti and
chitti under the readings of Derivation.FeminineActions.sense.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.AttestedFeminine

open Certified ActionRelations
open NominalUsage (Citation Evidence Documented Cited)
open RelationSuffix (offer Form read Exposed)

structure Archive where
  meaning : String
  heads : List Citation := []
  radical : String := ""
  examples : List Citation := []

def book (a : Archive) : Evidence := ⟨a.meaning,"",a.heads⟩
def usage (a : Archive) : Evidence := ⟨a.meaning,a.radical,a.examples⟩

def Disease (x : Input) (a : Archive) :=
  x.name = true ∧ Cited (usage a) x "aka" true

def Ang (x : Input) (a : Archive) :=
  "ṣ" ∈ x.marks ∨ Documented (book a) x

def vocalized (x : Input) : Product := ⟨x.left,"kṛp",add .ang⟩

def AngProduct (x : Input) (a : Archive) (p : Product) :=
  ("ṣ" ∈ x.marks ∧ p = offer x .ang) ∨
  (Documented (book a) x ∧
    ((x.key = "krap" ∧ p = vocalized x) ∨ (x.key ≠ "krap" ∧ p = offer x .ang)))

def Selected (a : Archive) (q : Query) :=
  Feminine q.x ∧
    ((Disease q.x a ∧ q.y = offer q.x .nvul) ∨
     (¬Disease q.x a ∧ (AngProduct q.x a q.y ∨ (¬Ang q.x a ∧ q.y = offer q.x .ktin))))

def nameTest (x : Input) (a : Archive) :=
  NominalUsage.issue NominalUsage.disease .nvul ⟨⟨x,offer x .nvul⟩,usage a⟩

theorem name_iff (x : Input) (a : Archive) :
    nameTest x a = true ↔ Feminine x ∧ Disease x a := by
  rw [nameTest,NominalUsage.exactDisease.iff_spec]
  simp [NominalUsage.Illness,Disease,RelationSuffix.gives_iff]

/-- Probe both possible hosts even when the spelling is unchanged.
Duplicate products are coalesced, distinct host alternatives are retained. -/
def exceptions (x : Input) (a : Archive) :=
  (RelationSuffix.unique [offer x .ang,vocalized x]).filter
    fun p => NominalUsage.ang ⟨⟨x,p⟩,book a⟩

theorem exceptions_iff (x : Input) (a : Archive) (p : Product) :
    p ∈ exceptions x a ↔ Feminine x ∧ AngProduct x a p := by
  rw [exceptions,List.mem_filter,RelationSuffix.unique_mem,NominalUsage.exactAng.iff_spec]
  simp only [NominalUsage.AngReading,RelationSuffix.gives_iff,
    RelationSuffix.result_iff,AngProduct,vocalized]
  apply and_iff_right_of_imp
  rintro ⟨_,⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩⟩ <;> simp

theorem ang_available (x : Input) (a : Archive) :
    (∃ p, p ∈ exceptions x a) ↔ Feminine x ∧ Ang x a := by
  simp only [exceptions_iff,Ang,AngProduct]
  constructor
  · rintro ⟨_,h,⟨m,_⟩|⟨m,_⟩⟩
    · exact ⟨h,.inl m⟩
    · exact ⟨h,.inr m⟩
  · rintro ⟨h,m|d⟩
    · exact ⟨_,h,.inl ⟨m,rfl⟩⟩
    · by_cases k : x.key = "krap"
      · exact ⟨_,h,.inr ⟨d,.inl ⟨k,rfl⟩⟩⟩
      · exact ⟨_,h,.inr ⟨d,.inr ⟨k,rfl⟩⟩⟩

def ordinary (x : Input) :=
  applyOne generalKtinTest .ktin .ordinary ⟨x,offer x .ktin⟩

theorem ordinary_iff (x : Input) : ordinary x = true ↔ Feminine x := by
  rw [ordinary,exactGeneralKtin.iff_spec]
  simp [GeneralKtinReading,RelationSuffix.gives_iff]

def choose (x : Input) (a : Archive) :=
  if nameTest x a then [offer x .nvul]
  else
    let others := exceptions x a
    if others.isEmpty && ordinary x then [offer x .ktin] else others

theorem empty_iff (x : Input) (a : Archive) :
    (exceptions x a).isEmpty = true ↔ ¬(Feminine x ∧ Ang x a) := by
  rw [← ang_available]
  cases exceptions x a <;> simp

theorem selected_iff (x : Input) (a : Archive) (p : Product) :
    p ∈ choose x a ↔ Selected a ⟨x,p⟩ := by
  simp only [choose,Selected]
  have hv : ((exceptions x a).isEmpty && ordinary x) = true ↔
      ¬(Feminine x ∧ Ang x a) ∧ Feminine x := by
    rw [Bool.and_eq_true,empty_iff,ordinary_iff]
  split
  · rename_i t
    obtain ⟨f,d⟩ := (name_iff ..).mp t
    simp [f,d]
  rename_i t
  split
  · rename_i u
    obtain ⟨k,f⟩ := hv.mp u
    have d : ¬ Disease x a := fun h => t ((name_iff ..).mpr ⟨f,h⟩)
    have n : ¬ Ang x a := fun h => k ⟨f,h⟩
    have no : ¬ AngProduct x a p :=
      fun e => k ((ang_available x a).mp ⟨p,(exceptions_iff ..).mpr ⟨f,e⟩⟩)
    simp [f,d,n,no]
  · rename_i u
    have nt := mt (name_iff x a).mpr t
    have nu := mt hv.mpr u
    by_cases f : Feminine x
    · have d : ¬ Disease x a := fun h => nt ⟨f,h⟩
      have k : Ang x a := by
        apply Classical.byContradiction
        intro e
        exact nu ⟨fun h => e h.2,f⟩
      simp [f,d,k,exceptions_iff]
    · simp [f,exceptions_iff]

theorem available (x : Input) (a : Archive) :
    (∃ p, p ∈ choose x a) ↔ Feminine x := by
  constructor
  · rintro ⟨p,h⟩
    exact ((selected_iff ..).mp h).1
  · intro f
    by_cases d : Disease x a
    · exact ⟨offer x .nvul,(selected_iff ..).mpr ⟨f,.inl ⟨d,rfl⟩⟩⟩
    · by_cases k : Ang x a
      · obtain ⟨p,e⟩ := (ang_available ..).mpr ⟨f,k⟩
        exact ⟨p,(selected_iff ..).mpr ⟨f,.inr ⟨d,.inl ((exceptions_iff ..).mp e).2⟩⟩⟩
      · exact ⟨offer x .ktin,(selected_iff ..).mpr ⟨f,.inr ⟨d,.inr ⟨k,rfl⟩⟩⟩⟩

theorem ready (x : Input) (a : Archive) : RelationSuffix.Ready (choose x a) := by
  intro p h
  rw [selected_iff] at h
  simp only [Selected] at h
  rcases h with
    ⟨_,⟨_,rfl⟩|⟨_,(⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩)|⟨_,rfl⟩⟩⟩
  all_goals exact List.cons_ne_nil _ _

def forms (x : Input) (a : Archive) := (choose x a).map read

-- connects: Panini.Certified.NominalUsage | Panini.Certified.ActionRelations | forms_iff | Either kind of positive evidence can replace an independently available ktin analysis in the same feminine frame.
-- connects: Panini.Certified.NominalUsage | Panini.Certified.EndingChanges | forms_iff | The normalized aka of the illness observation reappears only after marker deletion and expansion of the winning vu.
theorem forms_iff (x : Input) (a : Archive) (v : Form) :
    v ∈ forms x a ↔ ∃ p, Selected a ⟨x,p⟩ ∧ Exposed p v :=
  RelationSuffix.read_iff x _ _ (ready x a) (selected_iff x a) v

theorem distinct (x : Input) (a : Archive) : (forms x a).Nodup := by
  refine RelationSuffix.read_distinct _ (ready x a) ?_
  unfold choose
  split
  · simp
  · dsimp only
    split
    · simp
    · exact List.Nodup.sublist List.filter_sublist (RelationSuffix.unique_nodup _)

/-! Compare inventories *after* the marker pass. The short a form
also identifies which of the two possible hosts has survived. -/

def aka (x : Input) : Form :=
  ⟨x.left,x.sounds,.ordinary,['ṇ','l'],.ardhadhatuka,['a','k','a']⟩

def short (x : Input) (w : String) : Form :=
  ⟨x.left,w,.ordinary,['ṅ'],.ardhadhatuka,['a']⟩

def ti (x : Input) : Form :=
  ⟨x.left,x.sounds,.ordinary,['k','n'],.ardhadhatuka,['t','i']⟩

def Changed (x : Input) (a : Archive) (v : Form) :=
  ("ṣ" ∈ x.marks ∧ v = short x x.sounds) ∨
  (Documented (book a) x ∧ v = short x (if x.key = "krap" then "kṛp" else x.sounds))

theorem exposed (x : Input) (a : Archive) (v : Form) :
    v ∈ forms x a ↔ Feminine x ∧
      ((Disease x a ∧ v = aka x) ∨
       (¬Disease x a ∧ (Changed x a v ∨ (¬Ang x a ∧ v = ti x)))) := by
  rw [forms_iff]
  have fixed (p : Product) (h : Selected a ⟨x,p⟩) : Exposed p v ↔ v = read p := by
    apply RelationSuffix.exposed_iff
    intro e
    exact ready x a p ((selected_iff ..).mpr h) (by rw [e]; rfl)
  have iff (p : Product) : Selected a ⟨x,p⟩ ∧ Exposed p v ↔
      Selected a ⟨x,p⟩ ∧ v = read p := and_congr_right (fixed p)
  simp only [iff]
  simp only [Selected,AngProduct,Changed]
  constructor
  · rintro ⟨_,⟨f,⟨d,rfl⟩|⟨n,(⟨m,rfl⟩|⟨b,⟨e,rfl⟩|⟨e,rfl⟩⟩)|⟨k,rfl⟩⟩⟩,rfl⟩
    · exact ⟨f,.inl ⟨d,rfl⟩⟩
    · exact ⟨f,.inr ⟨n,.inl (.inl ⟨m,rfl⟩)⟩⟩
    · exact ⟨f,.inr ⟨n,.inl (.inr ⟨b,by rw [if_pos e]; rfl⟩)⟩⟩
    · exact ⟨f,.inr ⟨n,.inl (.inr ⟨b,by rw [if_neg e]; rfl⟩)⟩⟩
    · exact ⟨f,.inr ⟨n,.inr ⟨k,rfl⟩⟩⟩
  · rintro ⟨f,⟨d,rfl⟩|⟨n,(⟨m,rfl⟩|⟨b,rfl⟩)|⟨k,rfl⟩⟩⟩
    · exact ⟨offer x .nvul,⟨f,.inl ⟨d,rfl⟩⟩,rfl⟩
    · exact ⟨offer x .ang,⟨f,.inr ⟨n,.inl (.inl ⟨m,rfl⟩)⟩⟩,rfl⟩
    · split
      · rename_i e
        exact ⟨vocalized x,⟨f,.inr ⟨n,.inl (.inr ⟨b,.inl ⟨e,rfl⟩⟩)⟩⟩,rfl⟩
      · rename_i e
        exact ⟨offer x .ang,⟨f,.inr ⟨n,.inl (.inr ⟨b,.inr ⟨e,rfl⟩⟩)⟩⟩,rfl⟩
    · exact ⟨offer x .ktin,⟨f,.inr ⟨n,.inr ⟨k,rfl⟩⟩⟩,rfl⟩

def Enlarges (a b : Archive) :=
  a.meaning = b.meaning ∧ a.radical = b.radical ∧
  a.heads ⊆ b.heads ∧ a.examples ⊆ b.examples

theorem grow_book {a b : Archive} (g : Enlarges a b) (x : Input)
    (h : Documented (book a) x) : Documented (book b) x := by
  rcases h with ⟨c,hc,k,l,p,i⟩
  exact ⟨c,g.2.2.1 hc,by simpa only [book,NominalUsage.keyFor,g.1] using k,l,p,
    by simpa only [book,g.1] using i⟩

theorem grow_illness {a b : Archive} (g : Enlarges a b) (x : Input)
    (h : Disease x a) : Disease x b := by
  rcases h with ⟨n,c,hc,k,w,i⟩
  exact ⟨n,c,g.2.2.2 hc,by simpa only [usage,NominalUsage.keyFor,g.1] using k,
    by simpa only [usage,g.2.1] using w,i⟩

/-- The matching evidence persists. A result can disappear only through
a more specific grant. The old marker record tells exactly which grants
must still be absent in the extended collections. -/
theorem survives {x : Input} {a b : Archive} {v : Form}
    (g : Enlarges a b) (h : v ∈ forms x a) :
    v ∈ forms x b ↔
      (v.marks = ['k','n'] → ¬ Ang x b ∧ ¬ Disease x b) ∧
      (v.marks = ['ṅ'] → ¬ Disease x b) := by
  rw [exposed] at h ⊢
  rcases h with ⟨f,⟨d,rfl⟩|⟨_,(⟨m,rfl⟩|⟨j,rfl⟩)|⟨_,rfl⟩⟩⟩
  · simp [f,grow_illness g x d,aka]
  · simp [f,Changed,m,short,aka]
  · simp [f,Changed,grow_book g x j,short,aka]
  · simp [f,Changed,ti,short,aka,and_comm]

/-! ## From the observed aka to the disease derivative

Compute the common short a + ā contact once. Its remaining material
before the long vowel is the gap at 7.3.44. Only the affixal window
is converted to SLP1. The independent radical remains unchanged in
IAST throughout, including in the comparison with the quotation. -/

def tap (front : String) :=
  let s := front ++ "a"
  Feminines.run Feminines.regularA ⟨{word := s},s,.tap⟩

theorem tap_available (front : String) : tap front = true :=
  (Feminines.exactTap.iff_spec _).mpr ⟨⟨rfl,rfl⟩,.inr ⟨front.data,rfl⟩,rfl⟩

def contraction := YucName.join ['a'] ['A']

theorem contracted : contraction = ['A'] := by
  have h : Sandhi.Homogeneous (YucName.window ['a'] ['A']) :=
    (Sandhi.exactHomogeneous.iff_spec _).mp rfl
  exact ((YucName.join_iff ['a'] ['A'] ['A']).mp (.inl ⟨h,rfl⟩)).symm

def site (u k : Char) (contact : List Char) : VrddhiBases.Feminine :=
  {left := [],vowel := u,next := k,position := .affix,
   gap := contact.dropLast,
   following := if contact.getLast? == some 'A' then .ap else .other,
   out := ['i',k] ++ contact}

def restore (radical : String) (v : Form) : Option String :=
  match v.body with
  | [u,k,'a'] =>
    let q := site u k contraction
    if tap (radical ++ String.mk [u,k]) && VrddhiBases.apRun q then
      some (radical ++ YucName.render q.out)
    else none
  | _ => none

theorem restore_aka (x : Input) (b : String) : restore b (aka x) = some (b ++ "ikā") := by
  have edit : VrddhiBases.apRun (site 'a' 'k' ['A']) = true :=
    (VrddhiBases.exactAp.iff_spec _).mpr ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  simp only [restore,aka,tap_available,contracted,edit,Bool.true_and,if_true]
  rfl

def illnesses (x : Input) (a : Archive) := (forms x a).filterMap (restore a.radical)

/-- A single row has to carry the spelling, the role and the illness
index for the same head. Two rows cannot jointly supply these facts. -/
def IllnessRow (x : Input) (a : Archive) (c : Citation) :=
  c.key = NominalUsage.keyFor x (usage a) ∧ c.word = a.radical ++ "aka" ∧
    (x.sense,c.head) ∈ c.links ∧ c.head ∈ c.illnesses

theorem disease_iff (x : Input) (a : Archive) :
    Disease x a ↔ x.name = true ∧ ∃ c ∈ a.examples, IllnessRow x a c := by
  constructor
  · rintro ⟨n,c,h,k,w,i,he,l,t⟩
    subst i
    exact ⟨n,c,h,k,congrArg String.mk w,l,t rfl⟩
  · rintro ⟨n,c,h,k,w,l,t⟩
    exact ⟨n,c,h,k,congrArg String.data w,c.head,rfl,l,fun _ => t⟩

-- connects: Panini.Certified.NominalUsage | Panini.Certified.VrddhiBases | illness_stem | The same normalized aka that identifies an illness exposes an affixal k adjacent to the merged āp, giving ikā.
-- connects: Panini.Certified.Feminines | Panini.Certified.Sandhi | illness_stem | The feminine grant on the actual a-final derivative allows a single long vowel at the suffix contact.
theorem illness_stem (x : Input) (a : Archive) (w : String) :
    w ∈ illnesses x a ↔ Feminine x ∧ x.name = true ∧
      (∃ c ∈ a.examples, IllnessRow x a c) ∧ w = a.radical ++ "ikā" := by
  rw [illnesses,List.mem_filterMap]
  constructor
  · rintro ⟨v,h,e⟩
    rcases (exposed ..).mp h with ⟨f,⟨d,rfl⟩|⟨_,(⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩⟩⟩
    · rw [restore_aka] at e
      have k := (disease_iff ..).mp d
      exact ⟨f,k.1,k.2,(Option.some.inj e).symm⟩
    all_goals change none = some _ at e; contradiction
  · rintro ⟨f,n,h,rfl⟩
    exact ⟨aka x,(exposed ..).mpr ⟨f,.inl ⟨(disease_iff ..).mpr ⟨n,h⟩,rfl⟩⟩,restore_aka ..⟩

/-! ## Two dental-final bases

Use bare transitive bhid and chid in feminine action readings. The
dictionary row still has to link the action to its own head. The
contrasting ktin spellings report what the default gives in this
window when the special meaning has no matching entry. -/

inductive Root where
  | bhid | chid
  deriving DecidableEq

def front : Root → String
  | .bhid => "bhi"
  | .chid => "chi"

def meaning : Root → String
  | .bhid => "tearing"
  | .chid => "division in two"

def cutting (r : Root) : Input :=
  {key := front r ++ "d",sounds := front r ++ "d",gender := .fem,transitive := true}

def Found (r : Root) (a : Archive) :=
  ∃ c ∈ a.heads, c.key = NominalUsage.keyFor (cutting r) (book a) ∧
    (Sense.action,c.head) ∈ c.links ∧ c.word = front r ++ "dā" ∧ a.meaning = meaning r

theorem found_iff (r : Root) (a : Archive) : Documented (book a) (cutting r) ↔ Found r a := by
  have lex (w : String) : NominalUsage.Bhida w (cutting r).key (book a).interpretation ↔
      w = front r ++ "dā" ∧ a.meaning = meaning r := by
    cases r <;> simp [NominalUsage.Bhida,cutting,book,front,meaning]
  have ctx : NominalUsage.Companions (front r ++ "dā") (cutting r).left := by
    cases r <;> simp [NominalUsage.Companions,cutting,front]
  simp only [Documented,lex,Found]
  constructor
  · rintro ⟨c,h,k,l,_,w,s⟩
    exact ⟨c,h,k,l,w,s⟩
  · rintro ⟨c,h,k,l,w,s⟩
    exact ⟨c,h,k,l,w.symm ▸ ctx,w,s⟩

theorem cutting_forms (r : Root) (a : Archive) (v : Form) :
    v ∈ forms (cutting r) a ↔
      (Found r a ∧ v = short (cutting r) (cutting r).sounds) ∨
      (¬Found r a ∧ v = ti (cutting r)) := by
  have f : Feminine (cutting r) := ⟨rfl,.inl rfl⟩
  have d : ¬Disease (cutting r) a := fun h => Bool.false_ne_true h.1
  have m : "ṣ" ∉ (cutting r).marks := List.not_mem_nil
  have k : (cutting r).key ≠ "krap" := by cases r <;> decide
  simp only [exposed,f,d,Changed,Ang,found_iff,k,m,if_neg,false_and,false_or,
    not_false_eq_true,true_and]

/-- In the Sound alphabet vowel quantity is abstracted here. The
actual final ā or i remains in the output spelling. -/
def atD (right : List Sound) : ConsonantChoice.Contact :=
  {x := .d,right,padaEnd := false,out := .t}

def dental (right : List Sound) :=
  if ConsonantChoice.hardContact (atD right) then "t" else "d"

theorem dental_contacts : dental [.a] = "d" ∧ dental [.t,.i] = "t" := by
  have no : ¬ ConsonantChoice.HardContactSpec (atD [.a]) := by
    simp [ConsonantChoice.HardContactSpec,atD]
  have yes : ConsonantChoice.HardContactSpec (atD [.t,.i]) := by
    simp [ConsonantChoice.HardContactSpec,atD,ConsonantChoice.Car]
  exact ⟨if_neg (mt (ConsonantChoice.exactHard.iff_spec _).mp no),
    if_pos ((ConsonantChoice.exactHard.iff_spec _).mpr yes)⟩

def spellCut (v : Form) : Option String :=
  let start := v.host.dropRight 1
  match v.body with
  | ['a'] =>
    if tap v.host then some (start ++ dental [.a] ++ YucName.render contraction) else none
  | ['t','i'] => some (start ++ dental [.t,.i] ++ String.mk v.body)
  | _ => none

def stems (r : Root) (a : Archive) := (forms (cutting r) a).filterMap spellCut

theorem spellings (r : Root) :
    spellCut (short (cutting r) (cutting r).sounds) = some (front r ++ "dā") ∧
    spellCut (ti (cutting r)) = some (front r ++ "tti") := by
  simp only [spellCut,short,ti,tap_available,if_true,dental_contacts.1,
    dental_contacts.2,contracted]
  cases r <;> exact ⟨rfl,rfl⟩

-- connects: Panini.Certified.NominalUsage | Panini.Certified.ConsonantChoice | dental_stems | A matching dictionary entry allows aṅ before ṭāp, leaving d voiced in the exact place where the ktin fallback exposes t and devoices d.
theorem dental_stems (r : Root) (a : Archive) (w : String) :
    w ∈ stems r a ↔
      (Found r a ∧ w = front r ++ "dā") ∨
      (¬Found r a ∧ w = front r ++ "tti") := by
  rw [stems,List.mem_filterMap]
  constructor
  · rintro ⟨v,h,e⟩
    rcases (cutting_forms ..).mp h with ⟨d,rfl⟩|⟨n,rfl⟩
    · exact .inl ⟨d,Option.some.inj (e.symm.trans (spellings r).1)⟩
    · exact .inr ⟨n,Option.some.inj (e.symm.trans (spellings r).2)⟩
  · rintro (⟨d,rfl⟩|⟨n,rfl⟩)
    · exact ⟨_,(cutting_forms ..).mpr (.inl ⟨d,rfl⟩),(spellings r).1⟩
    · exact ⟨_,(cutting_forms ..).mpr (.inr ⟨n,rfl⟩),(spellings r).2⟩

/-! ## Controls

The dental examples vary the glossary and the role link independently.
The normalized discharge observation is the one used in NominalUsage.
All keys in the negative glossary test agree with the requested reading.
-/

private def record (x : Input) (gloss word : String) : Citation :=
  {key := ⟨x.key,x.history,x.left,x.gender,x.transitive,x.name,false,gloss⟩,
   word,head := 2,links := [(.agent,1),(.action,2)]}

private def tearing := record (cutting .bhid) "tearing" "bhidā"
private def divide := record (cutting .chid) "division in two" "chidā"
private def wall := record (cutting .bhid) "wall" "bhidā"

theorem dental_controls :
    stems .bhid {meaning := "tearing",heads := [tearing,tearing]} = ["bhidā"] ∧
    stems .bhid {meaning := "wall",heads := [wall]} = ["bhitti"] ∧
    stems .bhid {meaning := "tearing",heads := [{tearing with head := 1}]} = ["bhitti"] ∧
    stems .chid {meaning := "division in two",heads := [divide]} = ["chidā"] ∧
    stems .chid {meaning := "division in two",heads := []} = ["chitti"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def aging : Input := {key := "jṝ",sounds := "jṝ",gender := .fem,marks := ["ṣ"]}
private def mercy : Input := {key := "krap",sounds := "krap",gender := .fem}
private def compassion : Archive :=
  {meaning := "compassion",heads := [record mercy "compassion" "kṛpā"]}

theorem ang_controls :
    forms aging {meaning := "aging"} = [short aging "jṝ"] ∧
    forms {aging with gender := .masc} {meaning := "aging"} = [] ∧
    forms mercy compassion = [short mercy "kṛp"] ∧
    forms mercy {compassion with heads := []} = [ti mercy] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def flux : Input :=
  {key := "vah",sounds := "vah",left.chain := [.pra],gender := .fem,
   name := true,sense := .action,transitive := true}

private def row : Citation :=
  {record flux "grahaṇī" "pravāhaka" with illnesses := [2]}

private def attest : Archive :=
  {meaning := "grahaṇī",radical := "pravāh",examples := [row]}

theorem disease_controls :
    ordinary flux = true ∧ forms flux attest = [aka flux] ∧
    illnesses flux attest = ["pravāhikā"] ∧
    illnesses flux {attest with radical := "pravah"} = [] ∧
    illnesses flux {attest with examples := [{row with word := "pravāhikā"}]} = [] ∧
    forms flux {attest with examples := [{row with illnesses := [1]}]} = [ti flux] ∧
    illnesses flux {attest with examples := [{row with illnesses := [1]},
      {row with links := [(.action,1)]}]} = [] ∧
    illnesses flux {attest with examples := [row,row]} = ["pravāhikā"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Synthetic overlap tests add a marker solely to exercise the selector.
No Dhātupāṭha attribution is intended. The two hosts must remain distinct
in the first test. In the second, the specific naming prescription
displaces an available exception. -/
theorem overlap :
    let k := {mercy with marks := ["ṣ"]}
    let f := {flux with marks := ["ṣ"]}
    forms k compassion = [short k "krap",short k "kṛp"] ∧
    forms f {attest with examples := []} = [short f "vah"] ∧
    forms f attest = [aka f] :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.AttestedFeminine
