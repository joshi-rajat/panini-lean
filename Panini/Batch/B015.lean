import Std

/-!
# Pāṇini 1.4.40–59 — local kāraka and particle designations

Text and inherited terms, rows 281–300 of the pinned edition
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Examples and restrictions follow Jayāditya and Vāmana's Kāśikāvṛtti on these
rules, especially the examples with the hotṛ, dice, wages, fasting, milk,
and causatives on pp. 40–42 of https://www.wilbourhall.org/pdfs/kashika.pdf .
For the causative alternations see also
https://www.mmll.cam.ac.uk/files/handout_ruppel_february_2020.pdf .

Nat identifies a participant independently of its designation. All inputs are
analysed events, lexical readings and speaker construals. We do not parse
surface Sanskrit, infer the speaker's intentions, or assign case endings.
Each operation handles a local question. An empty result means no conclusion
from that operation. There is no global procedure for resolving conflicts.
-/

namespace Panini.Batch.B015

inductive Role where
  | kartr | karman | karana | sampradana | adhikarana | apadana | hetu
  deriving DecidableEq, Repr

/-! ## Independent participation, prompting, and the causee

In a simple event the speaker can present even a pot as acting independently.
An edge (a,b) records that b's participation is subordinate to a. The graph
is local to this event, before a new causer is introduced. We assume that all
participants and edges describe this one action. No animacy filter is used.
-/

structure Scene where
  participants : List Nat
  controls : List (Nat × Nat)
  objects : List Nat := []
  locations : List (Nat × Nat) := []

def baseAgent (s : Scene) (x : Nat) : Option Role :=
  if x ∈ s.participants ∧ x ∉ s.controls.map Prod.snd then some .kartr else none

-- coverage: 1.4.54 | independent_agent | In a simple control graph, a participant with no incoming dependency is kartṛ.
theorem independent_agent (s : Scene) (x : Nat) :
    baseAgent s x = some .kartr ↔ x ∈ s.participants ∧ ∀ y, (y,x) ∉ s.controls := by
  simp [baseAgent, List.mem_map, Prod.exists]

/-- One reading each, as in the Kāśikā. The first ten are two examples each
of going, knowing, eating, taking a verbal text as object, and intransitives.
The last is transitive cooking. No further senses or nested causatives. -/
inductive SimpleVerb where
  | gam | ya | budh | vid | bhuj | ash | adhiI | path | sit | lie
  | hr | kr | pac
  deriving DecidableEq, Repr

/-- Outer lists enumerate alternative analyses. Each inner list contains
simultaneous designations. This keeps the two readings of 1.4.53 distinct
from the two coexisting names of the causer under 1.4.55. -/
def causative (s : Scene) (v : SimpleVerb) (mover target x : Nat) : List (List Role) :=
  if mover ≠ target ∧ baseAgent s target = some .kartr then
    if x = mover then [[.kartr, .hetu]]
    else if x = target then
      match v with
      | .hr | .kr => [[.kartr], [.karman]]
      | .pac => [[.kartr]]
      | _ => [[.karman]]
    else []
  else []

-- coverage: 1.4.55 | mover_both | A distinct instigator of a base agent receives kartṛ and hetu in the same analysis.
theorem mover_both (s : Scene) (v : SimpleVerb) (m t : Nat) :
    causative s v m t m = [[.kartr, .hetu]] ↔
      m ≠ t ∧ t ∈ s.participants ∧ ∀ y, (y,t) ∉ s.controls := by
  simp [causative, independent_agent]

-- coverage: 1.4.52 | forced_causee | Ten simple readings from the five classes force the same original agent into the karman slot.
theorem forced_causee (s : Scene) (v : SimpleVerb) (m t : Nat)
    (h : m ≠ t) (ha : baseAgent s t = some .kartr) :
    causative s v m t t = [[.karman]] ↔
      v ∈ [.gam, .ya, .budh, .vid, .bhuj, .ash, .adhiI, .path, .sit, .lie] := by
  simp only [causative, if_pos (And.intro h ha), if_neg (Ne.symm h), if_pos (rfl : t = t)]
  cases v <;> decide

-- coverage: 1.4.53 | optional_causee | Only hṛ and kṛ among the sampled readings allow both retention and reassignment of the causee.
theorem optional_causee (s : Scene) (v : SimpleVerb) (m t : Nat)
    (h : m ≠ t) (ha : baseAgent s t = some .kartr) :
    ([.kartr] ∈ causative s v m t t ∧ [.karman] ∈ causative s v m t t) ↔
      v = .hr ∨ v = .kr := by
  simp only [causative, if_pos (And.intro h ha), if_neg (Ne.symm h), if_pos (rfl : t = t)]
  cases v <;> decide

example : causative ⟨[1,2], [(1,2)], [], []⟩ .gam 3 2 2 = [] := by decide
example : causative ⟨[1], [], [], []⟩ .pac 3 1 1 = [[.kartr]] := by decide

/-! ## Two linked speech acts

The first scene is the request or recitation to which the later utterance
responds. The two times are local to that exchange. We model śru in promising
and gṝ (gṛṇāti) in encouragement. "ā" stands for āṅ after marker removal.
-/
inductive Initiation where
  | request | recitation
  deriving DecidableEq

inductive Answer where
  | shru | gr
  deriving DecidableEq

def priorRole (s : Scene) (first second x : Nat) (kind : Initiation)
    (reply : Answer) (p : String) : Option Role :=
  let allowed := match kind, reply with
    | .request, .shru => ["prati", "ā"]
    | .recitation, .gr => ["anu", "prati"]
    | _, _ => []
  if first < second ∧ baseAgent s x = some .kartr ∧ p ∈ allowed then
    some .sampradana
  else none

-- coverage: 1.4.40 | promise_recipient | In a linked request and promise, prati or ā with śru selects the earlier independent requester.
theorem promise_recipient (s : Scene) (a b x : Nat) (p : String) :
    priorRole s a b x .request .shru p = some .sampradana ↔
      a < b ∧ (x ∈ s.participants ∧ ∀ y, (y,x) ∉ s.controls) ∧
        (p = "prati" ∨ p = "ā") := by
  by_cases hp : p = "prati" <;> simp [priorRole, independent_agent, hp, and_assoc]

-- coverage: 1.4.41 | reciter_recipient | In a recitation and its encouraging response, anu or prati with gṛṇāti selects the earlier reciter.
theorem reciter_recipient (s : Scene) (a b x : Nat) (p : String) :
    priorRole s a b x .recitation .gr p = some .sampradana ↔
      a < b ∧ (x ∈ s.participants ∧ ∀ y, (y,x) ∉ s.controls) ∧
        (p = "anu" ∨ p = "prati") := by
  by_cases hp : p = "anu" <;> simp [priorRole, independent_agent, hp, and_assoc]

example (s : Scene) (a b x : Nat) (p : String) :
    priorRole s a b x .request .gr p = none := by simp [priorRole]

/-! ## Relative prominence of means and intended goals

Positive values encode speaker-supplied ordinal ranks. Zero records no
positive contribution or intention. A maximum is computed over the actual
participants, so a highly ranked outsider cannot win. Equal maxima remain
candidates. No resolution of ties is asserted.
-/

def peak (rank : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => max (rank x) (peak rank xs)

theorem peak_le (rank : Nat → Nat) (xs : List Nat) (n : Nat) :
    peak rank xs ≤ n ↔ ∀ y ∈ xs, rank y ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak, Nat.max_le, ih]

def prominent (xs : List Nat) (rank : Nat → Nat) (x : Nat) : Bool :=
  decide (x ∈ xs ∧ 0 < rank x ∧ peak rank xs ≤ rank x)

inductive Activity where
  | cut | divPlay | fixedTermHire | outrightPurchase
  deriving DecidableEq

/-- Each entry is an allowed designation of the selected means. -/
def means (a : Activity) (xs : List Nat) (rank : Nat → Nat) (x : Nat) : List Role :=
  if prominent xs rank x then
    match a with
    | .divPlay => [.karana, .karman]
    | .fixedTermHire => [.karana, .sampradana]
    | _ => [.karana]
  else []

-- coverage: 1.4.42 | instrument_maximum | In four activities, karaṇa requires participation and positive maximal efficacy in the speaker's ranking.
theorem instrument_maximum (a : Activity) (xs : List Nat) (f : Nat → Nat) (x : Nat) :
    .karana ∈ means a xs f x ↔ x ∈ xs ∧ 0 < f x ∧ ∀ y ∈ xs, f y ≤ f x := by
  cases a <;> simp [means, prominent, peak_le]

-- coverage: 1.4.43 | dice_alternative | Only play with div also licenses karman for the selected instrument among these activities.
theorem dice_alternative (a : Activity) (xs : List Nat) (f : Nat → Nat) (x : Nat) :
    .karman ∈ means a xs f x ↔ a = .divPlay ∧ .karana ∈ means a xs f x := by
  unfold means
  split <;> cases a <;> simp

-- coverage: 1.4.44 | hire_alternative | Fixed-term hiring allows sampradāna alongside the instrumental analysis of payment, excluding outright purchase.
theorem hire_alternative (a : Activity) (xs : List Nat) (f : Nat → Nat) (x : Nat) :
    .sampradana ∈ means a xs f x ↔
      a = .fixedTermHire ∧ .karana ∈ means a xs f x := by
  unfold means
  split <;> cases a <;> simp

example : means .divPlay [1,2] id 1 = [] ∧
    means .divPlay [1,2] id 2 = [.karana, .karman] := by decide

/-! ## Locating the action

The relation (y,z) in locations means that y is situated at z in the action.
In this fragment only an agent or an independently identified object can
mediate support. Preverbs are supplied separately, in order, before sandhi.
For viś we include only the spatial resort-to-a-village construction of
the Kāśikā. Its conditioned variation in other uses, e.g. pāpe 'bhiniveśaḥ,
is outside this domain. The separate fasting reading of upa-vas implements
the vārttika in the commentary on 1.4.48.
https://vedicreader.com/v/s/1.4.47
https://vedicreader.com/v/s/1.4.48
-/

inductive SiteVerb where
  | shi | stha | aas | vishSpatial | vasDwell | vasFast | pac
  deriving DecidableEq

def supports (s : Scene) (z : Nat) : Bool :=
  s.locations.any fun q =>
    decide (q.2 = z) && (decide (baseAgent s q.1 = some .kartr) || decide (q.1 ∈ s.objects))

def shift (v : SiteVerb) (ps : List String) : Bool :=
  match v with
  | .shi | .stha | .aas => decide (ps = ["adhi"])
  | .vishSpatial => decide (ps = ["abhi", "ni"])
  | .vasDwell => decide (ps ∈ [["upa"], ["anu"], ["adhi"], ["ā"]])
  | .vasFast | .pac => false

def siteRole (s : Scene) (v : SiteVerb) (ps : List String) (z : Nat) : Option Role :=
  if supports s z then some (if shift v ps then .karman else .adhikarana)
  else none

-- coverage: 1.4.45 | bare_locus | An unprefixed event's locus is computed from the sites of its agents and objects.
theorem bare_locus (s : Scene) (v : SiteVerb) (z : Nat) :
    siteRole s v [] z = some .adhikarana ↔
      ∃ y, (y,z) ∈ s.locations ∧ (baseAgent s y = some .kartr ∨ y ∈ s.objects) := by
  have h : shift v [] = false := by cases v <;> decide
  simp [siteRole, h, supports, List.any_eq_true, Prod.exists]
  constructor
  · rintro ⟨y, _, hy, rfl, hk⟩
    by_cases ha : baseAgent s y = some .kartr
    · exact ⟨y, hy, Or.inl ha⟩
    · exact ⟨y, hy, Or.inr (hk ha)⟩
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, z, hy, rfl, fun ha => hk.resolve_left ha⟩

theorem site_object (s : Scene) (v : SiteVerb) (ps : List String) (z : Nat) :
    siteRole s v ps z = some .karman ↔ supports s z = true ∧ shift v ps = true := by
  cases h : supports s z <;> cases k : shift v ps <;> simp [siteRole, h, k]

-- coverage: 1.4.46 | posture_locus | For śī, sthā and ās a supported site is promoted exactly with the single preverb adhi.
theorem posture_locus (s : Scene) (v : SiteVerb) (ps : List String) (z : Nat)
    (hv : v ∈ [.shi, .stha, .aas]) :
    siteRole s v ps z = some .karman ↔ supports s z = true ∧ ps = ["adhi"] := by
  rw [site_object]
  cases v <;> simp_all [shift]

-- coverage: 1.4.47 | resort_locus | In the spatial viś construction a supported location becomes karman with ordered abhi and ni.
theorem resort_locus (s : Scene) (ps : List String) (z : Nat) :
    siteRole s .vishSpatial ps z = some .karman ↔
      supports s z = true ∧ ps = ["abhi", "ni"] := by
  simp [site_object, shift]

-- coverage: 1.4.48 | dwelling_locus | Four single preverbs promote a site of dwelling, with the fasting reading kept separate.
theorem dwelling_locus (s : Scene) (ps : List String) (z : Nat) :
    (siteRole s .vasDwell ps z = some .karman ↔
      supports s z = true ∧ ps ∈ [["upa"], ["anu"], ["adhi"], ["ā"]]) ∧
    (siteRole s .vasFast ["upa"] z = some .adhikarana ↔ supports s z = true) := by
  constructor
  · simp [site_object, shift]
  · simp [siteRole, shift]

example : siteRole ⟨[1,2], [(1,2)], [2], [(2,3)]⟩ .pac [] 3 = some .adhikarana := by
  decide
example : siteRole ⟨[1,2], [(1,2)], [], [(2,3)]⟩ .shi ["adhi"] 3 = none := by
  decide

/-! ## Direct and secondary objects

The speaker supplies the agent, participants implicated in the action,
each person's ranking of them as goals, and what actually happened to
each. In these examples zero includes both indifference and aversion.
For 1.4.50 we compare the actual effect to the effect on a normal goal of
the verb. Being present during the event does not suffice.
-/

inductive Event where
  | eat | see | go | milk | beg
  deriving DecidableEq

inductive Effect where
  | ingested | perceived | reached | obtained | accompanying
  deriving DecidableEq

def normalEffect : Event → Effect
  | .eat => .ingested
  | .see => .perceived
  | .go => .reached
  | .milk | .beg => .obtained

structure Pursuit where
  actor : Nat
  affected : List Nat
  wish : Nat → Nat → Nat
  effect : Nat → Effect

def direct (v : Event) (f : Pursuit) (x : Nat) : Option Role :=
  if prominent f.affected (f.wish f.actor) x then some .karman
  else if x ∈ f.affected ∧ f.wish f.actor x = 0 ∧ f.effect x = normalEffect v then
    some .karman
  else none

-- coverage: 1.4.49 | intended_object | Among positively desired participants only a maximum in the agent's own goal ranking qualifies.
theorem intended_object (v : Event) (f : Pursuit) (x : Nat)
    (h : 0 < f.wish f.actor x) :
    direct v f x = some .karman ↔
      x ∈ f.affected ∧ ∀ y ∈ f.affected, f.wish f.actor y ≤ f.wish f.actor x := by
  simp [direct, prominent, h, Nat.ne_of_gt h, peak_le]

-- coverage: 1.4.50 | unintended_object | An undesired participant qualifies through the same actual effect as on the normal goal of the action.
theorem unintended_object (v : Event) (f : Pursuit) (x : Nat)
    (h : f.wish f.actor x = 0) :
    direct v f x = some .karman ↔ x ∈ f.affected ∧ f.effect x = normalEffect v := by
  simp [direct, prominent, h]

/-- A lower positive preference does not license 1.4.50. A different
participant's contrary ranking cannot change the selected goal. -/
theorem lesser_goal (v : Event) (f : Pursuit) (x y : Nat)
    (hy : y ∈ f.affected) (hx : 0 < f.wish f.actor x)
    (h : f.wish f.actor x < f.wish f.actor y) :
    direct v f x ≠ some .karman := by
  intro hk
  exact Nat.not_le_of_gt h (((intended_object v f x hx).mp hk).2 y hy)

/-- No desire for either participant. Only the swallowed item is karman. -/
def unwantedMeal : Pursuit :=
  ⟨0, [1,2], fun _ _ => 0, fun x => if x = 1 then .ingested else .accompanying⟩

example : direct .eat unwantedMeal 1 = some .karman ∧ direct .eat unwantedMeal 2 = none := by
  decide

/-- An origin pair (a,b) says that b is sought from a. Only two attested
ditransitive frames (duh, yāc) are modelled. The theme must be a distinct,
positively ranked maximum. A separately specified role, e.g. apādāna for
the cow, takes precedence. This is a local extension of the object set. -/
def secondary (v : Event) (f : Pursuit) (origins : List (Nat × Nat))
    (x : Nat) (prior : Option Role) : Option Role :=
  match prior with
  | some r => some r
  | none =>
    if v ∈ [.milk, .beg] ∧ origins.any (fun q =>
        decide (q.1 = x ∧ q.2 ≠ x) && prominent f.affected (f.wish f.actor) q.2)
    then some .karman else none

-- coverage: 1.4.51 | secondary_object | Unspecified sources in duh and yāc require a distinct, maximally desired theme in a source relation.
theorem secondary_object (v : Event) (f : Pursuit) (pairs : List (Nat × Nat)) (x : Nat) :
    secondary v f pairs x none = some .karman ↔
      v ∈ [.milk, .beg] ∧ ∃ y, (x,y) ∈ pairs ∧ y ≠ x ∧ y ∈ f.affected ∧
        0 < f.wish f.actor y ∧ ∀ z ∈ f.affected, f.wish f.actor z ≤ f.wish f.actor y := by
  simp [secondary, List.any_eq_true, Prod.exists, prominent, peak_le, and_assoc]
  intro _
  constructor
  · rintro ⟨_, y, hp, rfl, hr⟩
    exact ⟨y, hp, hr⟩
  · rintro ⟨y, hp, hr⟩
    exact ⟨x, y, hp, rfl, hr⟩

theorem specified_source_preserved (v : Event) (f : Pursuit) (pairs : List (Nat × Nat))
    (x : Nat) (r : Role) : secondary v f pairs x (some r) = some r := rfl

def milking : Pursuit :=
  ⟨0, [1,2], fun _ y => if y = 2 then 1 else 0,
    fun y => if y = 2 then .obtained else .accompanying⟩

example : direct .milk milking 2 = some .karman ∧
    direct .milk milking 1 = none ∧
    secondary .milk milking [(1,2)] 1 none = some .karman ∧
    secondary .milk milking [(1,2)] 1 (some .apadana) = some .apadana ∧
    secondary .milk milking [(1,2)] 2 none = none := by decide

/-! ## The nipāta heading and two lexical lists

The numeric index is local to 1.4. An application within the heading keeps
its own names as well. Only 57–59 have lexical bodies here. The cādi sample
is disjoint from prādi by choice. The prādi spellings distinguish nis/nir
and dus/dur and normalize āṅ to ā. Lexical use and connection with the
action are supplied before sandhi. Further gati and karmapravacanīya
analyses are outside this section.
https://sanskritdictionary.com/panini/1-4-58
https://sanskritdictionary.com/panini/1-4-59
https://www.premabase.com/siddhanta-kaumudi/p01/textbook/index.html
-/

inductive Tag where
  | nipata | upasarga | gati | karmapravacaniya
  deriving DecidableEq

inductive Use where
  | substance | separate | withAction
  deriving DecidableEq

def inContext (n : Nat) (localNames : List Tag) : List Tag :=
  if 56 < n ∧ n < 97 then .nipata :: localNames else localNames

-- coverage: 1.4.56 | inherited_nipata | A successful local application after 56 and before 97 inherits nipāta without erasing its own names.
theorem inherited_nipata (n : Nat) (ts : List Tag) :
    (.nipata ∈ inContext n ts ↔ (56 < n ∧ n < 97) ∨ .nipata ∈ ts) ∧
    (∀ t ∈ ts, t ∈ inContext n ts) := by
  unfold inContext
  split
  · rename_i h
    simp [h]
    exact fun _ ht => Or.inr ht
  · rename_i h
    simp [h]

def cadi : List String := ["ca", "vā", "ha", "aha", "eva", "evam", "paśu"]

def pradi : List String :=
  ["pra", "parā", "apa", "sam", "anu", "ava", "nis", "nir", "dus", "dur", "vi",
   "ā", "ni", "adhi", "api", "ati", "su", "ud", "abhi", "prati", "pari", "upa"]

def tags (w : String) (u : Use) : List Tag :=
  if u = .substance then []
  else if w ∈ pradi then
    if u = .withAction then inContext 59 [.upasarga] else inContext 58 []
  else if w ∈ cadi then inContext 57 []
  else []

-- coverage: 1.4.57 | cadi_nipata | Seven cādi readings give nipāta alone under a non-substantial use, including the paśu contrast.
theorem cadi_nipata (w : String) (u : Use) (h : w ∈ cadi) :
    tags w u = [.nipata] ↔ u ≠ .substance := by
  have hd : ∀ p ∈ cadi, p ∉ pradi := by decide
  cases u <;> simp [tags, inContext, h, hd w h]

-- coverage: 1.4.58 | pradi_nipata | A member of the normalized prādi list receives nipāta in either non-substantial use.
theorem pradi_nipata (w : String) (u : Use) (h : w ∈ pradi) :
    .nipata ∈ tags w u ↔ u ≠ .substance := by
  cases u <;> simp [tags, inContext, h]

-- coverage: 1.4.59 | upasarga_iff | Exactly the action-linked prādi items in the represented domain receive upasarga.
theorem upasarga_iff (w : String) (u : Use) :
    .upasarga ∈ tags w u ↔ w ∈ pradi ∧ u = .withAction := by
  by_cases hp : w ∈ pradi <;> by_cases hc : w ∈ cadi <;>
    cases u <;> simp [tags, inContext, hp, hc]

theorem promoted_preverbs (s : Scene) (v : SiteVerb) (ps : List String) (z : Nat)
    (h : siteRole s v ps z = some .karman) :
    ∀ p ∈ ps, .upasarga ∈ tags p .withAction := by
  have hs := ((site_object s v ps z).mp h).2
  have hm : ps ∈ [["abhi", "ni"], ["upa"], ["anu"], ["adhi"], ["ā"]] := by
    cases v <;> simp [shift] at hs ⊢ <;> simp [hs]
  have table : ∀ qs ∈ [["abhi", "ni"], ["upa"], ["anu"], ["adhi"], ["ā"]],
      ∀ p ∈ qs, p ∈ pradi := by decide
  intro p hp
  exact (upasarga_iff p .withAction).mpr ⟨table ps hm p hp, rfl⟩

example : tags "paśu" .substance = [] ∧ tags "paśu" .separate = [.nipata] ∧
    tags "ca" .withAction = [.nipata] ∧ tags "pra" .separate = [.nipata] ∧
    tags "pra" .withAction = [.nipata, .upasarga] := by decide

example : inContext 96 [.karmapravacaniya] = [.nipata, .karmapravacaniya] ∧
    inContext 97 [] = [] := by decide

end Panini.Batch.B015
