import Panini.Derivation.Tatpurusha
import Panini.Derivation.Krtya
import Panini.Derivation.ActionNoun
import Panini.Batch.B048
import Panini.Batch.B054
import Panini.Batch.B058
import Panini.Batch.B061
import Panini.Batch.B141
import Panini.Batch.B159
import Panini.Batch.B173

/-!
# What can license a compound with a kṛt head?

The governor and dependent tokens, their distinct referents, dependency
graph and expansion numbers follow Tatpurusha. We compare licensed
structures, before external inflection or sandhi. An option with no
members is a retained free construction. No options means that this
specific derivation did not succeed. The verb readings and graded bases
are supplied, as are any accompanying agents in the ordinary action
noun construction. Unless stated otherwise a governor is unprefixed
and we are outside the special future domain.

The first comparison is the Kāśikā's brāhmaṇa + kartavya contrast.
We take the two passive agent case choices for both 3.1.96 homophones,
as both are kṛtyas. The stem input kar- is after guṇa. The two markers
are kept distinct even though we print no lexical accent.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.96.htm
-/

namespace Panini.Derivation.RestrictedCompounds

open Batch Tatpurusha

/-- Run the genitive construction on a licensed expansion. Reuse
the original computation of internal deletion and member order. -/
def gen (q : Input) (f : B022.Form) (s : B022.Sense) (role : B022.Relation)
    (u : B022.Use := .usual) : List Result :=
  if linked q then (governed q f s role u).map (emit q .gen) else []

/-- Ask only for derivatives with this post-marker suffix. -/
def homophones : List B036.Affix :=
  (Krtya.menu (Krtya.base .kr) .kr).filter fun a => a.residue == "tavya"

-- coverage: 3.1.96 | two_sources | The resolved kṛ menu has exactly two distinct sources of the printed suffix tavya.
theorem two_sources : homophones = [.tavyat, .tavya] := by decide

def tavyaCases (q : Input) (a : B036.Affix) (k : B027.Vibhakti) : List Result :=
  match k with
  | .gen => gen q (if a = .tavyat then .tavyat else .tavya) .ordinary .agent
  | .instr => if linked q then (options q .tavyaAgent k).map (emit q k) else []
  | _ => []

def passive (q : Input) : List (B036.Affix × Result) :=
  homophones.flatMap fun a =>
    if q.head = "kar" ++ a.residue then
      ((casesFor q .tavyaAgent).flatMap (tavyaCases q a)).map fun t => (a, t)
    else []

-- coverage: 2.2.11 | passive_exact | The genitive expansion of passive kṛ can compound only under the marked tavyat analysis of kartavya.
-- coverage: 2.3.71 | passive_exact | Both agent cases remain available with each suffix, preserving their two distinct histories.
-- connects: Panini.Derivation.Krtya | Panini.Derivation.Tatpurusha | passive_exact | Filter the resolved kṛtyas by spelling before case expansion, compound licensing and internal deletion.
-- connects: Panini.Batch.B036 | Panini.Batch.B022 | passive_exact | Identical residues retain their original suffix identities through the genitive prohibition.
theorem passive_exact (q : Input) :
    passive q = if linked q ∧ q.head = "kartavya" then
      [(.tavyat, phrase q .gen), (.tavyat, compound q .gen), (.tavyat, phrase q .instr),
       (.tavya, phrase q .gen), (.tavya, phrase q .instr)] else [] := by
  rw [passive, two_sources]
  have hc : casesFor q .tavyaAgent = [.gen, .instr] := rfl
  have hi : options q .tavyaAgent .instr = [none] := by
    have hn := instrumental_iff q .tavyaAgent
    simp [hc] at hn
    simp [options, hn]
  by_cases h : q.head = "kartavya"
  · cases hl : linked q <;>
      simp only [List.flatMap_cons, List.flatMap_nil, hc, tavyaCases, hi, gen, hl,
        show "kar" ++ B036.Affix.tavya.residue = "kartavya" by rfl,
        show "kar" ++ B036.Affix.tavyat.residue = "kartavya" by rfl, h,
        true_and, false_and, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp only [List.flatMap_cons, List.flatMap_nil,
      show "kar" ++ B036.Affix.tavya.residue = "kartavya" by rfl,
      show "kar" ++ B036.Affix.tavyat.residue = "kartavya" by rfl, h, and_false, ↓reduceIte]
    rfl

def passiveSources (q : Input) : List B036.Affix :=
  (passive q).filterMap fun t => t.2.members.map fun _ => t.1

theorem recover_marker (q : Input) (a : B036.Affix) :
    a ∈ passiveSources q ↔ linked q ∧ q.head = "kartavya" ∧ a = .tavyat := by
  unfold passiveSources
  rw [passive_exact]
  by_cases h : linked q ∧ q.head = "kartavya"
  · simp [h.1, h.2, phrase, compound]
  · simp [h, ← and_assoc]

/-! ### Feminine action nouns in -ikā

Turn-taking, debt and game names follow the Kāśikā. Only the indicated
ṇvuc and ṇvul alternatives are queried. A prior empty list means that
other suffixes are outside this question. We take the vocalic grade of
śāy-, bhakṣ- and bhañj- as supplied. We also presuppose feminine āp and
the final ā junction. The productive pre-k change consumes the actual
aka substitution. The letters v, u, a, k and i are common to SLP1 and
IAST. The left string is opaque to the simple-origin branch.

Feminine aka is the expressly mentioned exception to the competition
for the genitive at 2.3.66. We therefore input an already licensed
agent or object genitive and never infer the 2.2.14 bar from the mere
presence of a second participant in this construction. A game's name
uses its object as first member. A queried actor is outside this route.
The agent and object renderings each show just the two queried tokens.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.66.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
-/

def ika (stem : String) : B054.Affix → List String
  | .nvul | .nvuc =>
    match B159.glideAffix true ['v', 'u'] with
    | [v, k, 'a'] =>
      (B173.preK .variants { left := stem, vowel := v, next := k }).map
        fun i => stem ++ String.mk [i, k, 'ā']
    | _ => []
  | _ => []

-- coverage: 7.1.1 | same_ika | For both feminine suffixes use the same nasal vu to aka substitution before the vowel test.
-- coverage: 7.3.44 | same_ika | Simple direct āp changes the a before this affixal k to i for either citation.
-- connects: Panini.Batch.B159 | Panini.Batch.B173 | same_ika | The three substituted characters identify the site of feminine i.
theorem same_ika (stem : String) (a : B054.Affix) :
    ika stem a = if a = .nvul ∨ a = .nvuc then [stem ++ "ikā"] else [] := by
  cases a <;> rfl

inductive Frame where
  | turn
  | debt
  | breaking (tree : B054.Tree) (named : Bool)
  deriving DecidableEq

def Frame.suffixes : Frame → List B054.Affix
  | .turn => B054.contextual .turn false []
  | .debt => B054.contextual .debt false []
  | .breaking t n => B054.contextual (.breaking t n) false []

def Frame.base : Frame → String
  | .turn => "śāy"
  | .debt => "bhakṣ"
  | .breaking .. => "bhañj"

def treeName : B054.Tree → String
  | .sala => "śāla"
  | .tala => "tāla"

def Frame.heads (f : Frame) := f.suffixes.flatMap (ika f.base)

-- coverage: 3.3.109 | head_paths | The game-naming reading supplies ṇvul in both tree examples. A descriptive reading has no such offer.
-- coverage: 3.3.111 | head_paths | Project the ṇvuc branch for turns and debt to śāyikā and bhakṣikā.
-- connects: Panini.Batch.B054 | Panini.Batch.B173 | head_paths | The contextual offer supplies the source and the site for the feminine derivative.
theorem head_paths (t : B054.Tree) (n : Bool) :
    Frame.turn.heads = ["śāyikā"] ∧ Frame.debt.heads = ["bhakṣikā"] ∧
    (Frame.breaking t n).heads = (if n then ["bhañjikā"] else []) := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩

inductive Participant where
  | agent | object
  deriving DecidableEq

def Participant.relation : Participant → B022.Relation
  | .agent => .agent
  | .object => .patient false

def Frame.fits (q : Input) (p : Participant) : Frame → Bool
  | .turn => decide (p = .agent)
  | .debt => true
  | .breaking t _ => decide (p = .object ∧ q.dep = treeName t)

def Frame.use : Frame → B022.Use
  | .breaking _ true => .game
  | _ => .usual

def feminine (q : Input) (p : Participant) (f : Frame) : List Result :=
  if f.fits q p ∧ q.head ∈ f.heads then gen q .aka .action p.relation f.use else []

-- coverage: 2.2.15 | role_split | In the feminine action-aka branch an agent cannot compound. A corresponding object in the debt construction retains both alternatives.
-- connects: Panini.Batch.B054 | Panini.Batch.B022 | role_split | A derived ṇvuc head enters the restriction on the genitive's role.
theorem role_split (q : Input) (p : Participant) :
    feminine q p .turn =
      (if linked q ∧ q.head = "śāyikā" ∧ p = .agent then [phrase q .gen] else []) ∧
    feminine q p .debt =
      (if linked q ∧ q.head = "bhakṣikā" then
        if p = .agent then [phrase q .gen] else [phrase q .gen, compound q .gen]
       else []) := by
  have h := head_paths .sala true
  cases p <;> cases hl : linked q <;>
    simp [feminine, h.1, h.2.1, Frame.fits, gen, hl, Frame.use, Participant.relation] <;>
    first | rfl | exact ⟨rfl, rfl⟩

-- coverage: 2.2.17 | game_exact | A linked object under the matching named bhañj game requires the ordered compound, with no free genitive alternative.
-- connects: Panini.Derivation.Tatpurusha | Panini.Batch.B054 | game_exact | The lexicalized game reading supplies both the actual derivative and its obligatory order after case deletion.
theorem game_exact (q : Input) (t : B054.Tree) (n : Bool) (p : Participant) :
    feminine q p (.breaking t n) =
      if linked q ∧ n ∧ p = .object ∧ q.dep = treeName t ∧ q.head = "bhañjikā"
      then [compound q .gen] else [] := by
  have h := (head_paths t n).2.2
  cases n <;> cases p <;> cases hl : linked q <;>
    simp [feminine, h, Frame.fits, gen, hl, Frame.use, Participant.relation] <;>
    split <;> rfl

theorem recover_game (q : Input) (f : Frame) (p : Participant) :
    feminine q p f = [compound q .gen] ↔
      linked q ∧ p = .object ∧ q.head = "bhañjikā" ∧
        ∃ t, f = .breaking t true ∧ q.dep = treeName t := by
  cases f with
  | breaking t n =>
    rw [game_exact]
    split
    · rename_i h
      exact iff_of_true rfl ⟨h.1, h.2.2.1, h.2.2.2.2, t, by rw [h.2.1], h.2.2.2.1⟩
    · rename_i h
      apply iff_of_false (by simp)
      rintro ⟨hl, hp, hh, t', he, hd⟩
      cases he
      exact h ⟨hl, rfl, hp, hd, hh⟩
  | turn =>
    rw [(role_split q p).1]
    split <;> simp [phrase, compound]
  | debt =>
    rw [(role_split q p).2]
    cases p <;> split <;> simp [phrase, compound]

/-- Replace only the lexical head in an interface. The two analyses use
the same governor identifier and the same set of other role links. -/
def withHead (q : Input) (s : String) : Input := { q with head := s }

-- coverage: 2.2.14 | competitor | For an ordinary action noun with a competing agent, the compound disappears. The debt noun bhakṣikā retains the object alternative.
-- connects: Panini.Batch.B027 | Panini.Batch.B022 | competitor | Compare a true same-governor competition to the feminine aka exception on the same graph.
theorem competitor (q : Input) (h : linked q) :
    (compounds q .actionObject = [] ↔
      (⟨q.governorId, .agent⟩ : B027.Link) ∈ q.other) ∧
    let d := withHead q "bhakṣikā"
    feminine d .object .debt = [phrase d .gen, compound d .gen] := by
  constructor
  · rw [compounds, complete, if_pos h, expected]
    split <;> simp_all [phrase, compound]
  · dsimp only
    rw [(role_split _ _).2, if_pos ⟨h, rfl⟩]
    rfl

/-! ### The same yājakādi entries in two rules

Restrict the lexical overlap of B022 and B141 to yājaka and pūjaka.
Both are agent nouns in aka here, with a genuine object genitive. The
other agent keys represent the Kāśikā's unlisted ordinary example and
a livelihood example. An occupational reading is supplied only for the
two lekhaka combinations illustrated below. Input tracks are independent
lexical accents, one slot per vowel. None in a list is a free phrase
with no compound accent computation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.151.htm
-/

inductive Agent where
  | yajaka | pujaka | bhojaka | lekhaka
  deriving DecidableEq

def Agent.key : Agent → String
  | .yajaka => "yājaka"
  | .pujaka => "pūjaka"
  | .bhojaka => "bhojaka"
  | .lekhaka => "lekhaka"

def occupation (q : Input) (agent : Agent) : Prop :=
  agent = .lekhaka ∧ (q.dep = "danta" ∨ q.dep = "nakha")

instance (q : Input) (a : Agent) : Decidable (occupation q a) := by
  unfold occupation
  infer_instance

def accent (p : B023.Pair) (l r : B141.Accent) :=
  B141.krtAccent ⟨p.1, p.2, .karaka .other, .other, .agent, .ordinary⟩ l r

def tracks (q : Input) (agent : Agent) (trade : Bool) (l r : B141.Accent) :=
  if trade → occupation q agent then
    (derive (withHead q agent.key) (.akaObject trade)).map fun x =>
      x.members.bind fun p => accent p l r
  else []

theorem ordered_agent (q : Input) (a : Agent) :
    ordered (withHead q a.key) = (q.dep, a.key) := by
  cases a <;> simp [ordered, withHead, Agent.key]

-- coverage: 2.2.9 | usual_tracks | Ordinary yājaka and pūjaka retain both a free phrase and a licensed object compound.
-- coverage: 2.2.16 | usual_tracks | Ordinary agentive bhojaka and lekhaka have only the free genitive here and no compound accent.
-- coverage: 6.2.151 | usual_tracks | The yājakādi entries that reopen this genitive route also force the single final high.
-- connects: Panini.Batch.B022 | Panini.Batch.B141 | usual_tracks | Compare the two lexical lists after actual licensing. Each emitted ordered pair supplies the accent key.
theorem usual_tracks (q : Input) (a : Agent) (l r : B141.Accent) :
    tracks q a false l r = if linked q then
      if a = .yajaka ∨ a = .pujaka then [none, some (B141.anta l r)] else [none]
      else [] := by
  have h : linked (withHead q a.key) = linked q := rfl
  simp only [tracks, complete, h, Bool.false_eq_true, false_implies, ↓reduceIte]
  cases linked q <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil]
  simp only [expected, apply_ite (List.map _), List.map_cons, List.map_nil,
    phrase, compound, ordered_agent]
  cases a <;> rfl

-- coverage: 2.2.17 | trade_tracks | In the two sampled crafts a linked lekhaka livelihood is obligatory, removing the free branch.
-- coverage: 6.2.139 | trade_tracks | The craft compound retains the kṛt's supplied accent after the object, outside the two yājakādi exceptions.
-- connects: Panini.Derivation.Tatpurusha | Panini.Batch.B141 | trade_tracks | Derive the compulsory compound and use its actual ordered members for accent.
theorem trade_tracks (q : Input) (a : Agent) (l r : B141.Accent) :
    tracks q a true l r =
      if linked q ∧ occupation q a then [some (B141.keepRight l r)] else [] := by
  have h : linked (withHead q a.key) = linked q := rfl
  by_cases ho : occupation q a
  · simp only [tracks, ho, imp_true_iff, ↓reduceIte, complete, h, and_true]
    cases linked q <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil]
    simp only [expected, List.map_cons, List.map_nil, compound, ordered_agent]
    rw [ho.1]
    rfl
  · simp [tracks, ho]

/-! ### Which kta?

These probes supply a pre-analysed head to the same case and compound
interface. We test just honour in 3.2.188 and the intransitive part of
the place reading in 3.4.76. The stem keys must agree with the root
analyses, which are not inferred from spelling. For the contrasting
action reading we select only hasita from the independently generated
heads of has and assume a residual genitive as in B022.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm
-/

def esteem (q : Input) (t : B048.Time) (sounds : List String) (s : B048.Sense) :=
  if s = .honour ∧ B048.presentKta t sounds s then derive q .presentAgent else []

def place (q : Input) (u : B061.Use) :=
  if u.objectId = none ∧ .locus ∈ B061.readings u .kta then derive q .placeAgent else []

def laughter (q : Input) :=
  if (.kta, q.head) ∈ ActionNoun.stems (.simple .has) .free
  then gen q .kta .action .possession else []

-- coverage: 2.2.12 | esteem_iff | A linked honour reading leaves exactly the present agent genitive phrase, with no compound.
-- coverage: 2.3.67 | esteem_iff | Present patient kta of honour restores an agent genitive in the attested reading.
-- connects: Panini.Batch.B048 | Panini.Derivation.Tatpurusha | esteem_iff | Time and sense from the present extension gate the case and compound analysis.
theorem esteem_iff (q : Input) (t : B048.Time) (sounds : List String) (s : B048.Sense) :
    esteem q t sounds s =
      if linked q ∧ t = .present ∧ s = .honour then [phrase q .gen] else [] := by
  by_cases hs : s = .honour
  · subst s
    by_cases ht : t = .present <;> simp [esteem, B048.presentKta, ht, complete, expected]
  · simp [esteem, hs]

-- coverage: 2.2.13 | place_iff | A locus reading in the intransitive sample blocks the compound despite a legitimate agent genitive.
-- coverage: 2.3.68 | place_iff | Restore the agent genitive for intransitive kta whenever the location interpretation is offered.
-- connects: Panini.Batch.B061 | Panini.Derivation.Tatpurusha | place_iff | Require the locus alternative of the supplied kta before case selection.
theorem place_iff (q : Input) (u : B061.Use) :
    place q u = if linked q ∧ u.objectId = none ∧ u.sense ≠ .other
      then [phrase q .gen] else [] := by
  simp only [place, (B061.locusKta u .kta).1, true_and, complete, expected]
  by_cases h : linked q <;> simp [h]

-- connects: Panini.Derivation.ActionNoun | Panini.Batch.B022 | laughter_iff | The kta branch of has admits both alternatives, unlike the present and place analyses.
theorem laughter_iff (q : Input) :
    laughter q = if linked q ∧ q.head = "hasita"
      then [phrase q .gen, compound q .gen] else [] := by
  have hh : ActionNoun.stems (.simple .has) .free = [(.kta, "hasita"), (.lyut, "hasana")] := by
    decide
  by_cases h : q.head = "hasita" <;> cases hl : linked q <;> simp [laughter, hh, gen, h, hl]
  rfl

/-! ### Indeclinable kṛts

No genitive construction here. A positive sequence has a single
earlier occurrence, the same actor and strict precedence. In the
Kāśikā on 3.4.26, ktvā is available by vāsarūpa. Only ṇamul is
prescribed *with this upapada*. At 3.4.24 both are prescribed together
and the optional finite paraphrase survives. We keep the prescription
separate from the complete offer list. A third query uses ūrī in the
acceptance sense with kṛ. Its compound is a gati compound rather than
an instance of the rule for upapada. These queries each assume the left
word is related to the first action.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm
  (Kāśikā heading 1.4.61)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
-/

inductive Context where
  | taste | first | accept
  deriving DecidableEq

def offers (a b : B058.Event) : Context → List B058.Realization
  | .taste => (B058.krForms "कृ" (.seasoning a b "स्वादु")).map .single
  | .first => B058.sequenceForms a b (.adverb "अग्रे")
  | .accept => B058.sequenceForms a b (.plain 0)

def singleEnding : B058.Realization → Option B023.Ending
  | .single .namul => some .namul
  | .single .ktva => some .ktva
  | _ => none

def prescribed (c : Context) (xs : List B058.Realization) : List B023.Ending :=
  let all := xs.filterMap singleEnding
  match c with
  | .taste => all.filter (· == .namul)
  | .first => all
  | .accept => []

/-- The finite paraphrase at agre is checked separately. An independent
ktvā of the seasoning contrast is absent from the contextual pool. -/
def joining (c : Context) (pool : List B023.Ending) (x : B058.Realization) :=
  match singleEnding x with
  | none => if x = B058.Realization.finite then B023.analyze (.upapada .finite) else none
  | some e =>
    match c with
    | .accept =>
      let g := B016.classify (B016.particle .uri) (some .kr)
      B023.analyze (.particle "ūrī" (if g.gati = B016.Gati.required then .connected else .unconnected))
    | .taste => B023.analyze (.upapada (.indecl 26 pool e))
    | .first => B023.analyze (.upapada (.indecl 24 pool e))

def structures (c : Context) (a b : B058.Event) : List (B058.Realization × Bool) :=
  let xs := offers a b c
  xs.flatMap fun x =>
    match joining c (prescribed c xs) x with
    | some (_, .required) => [(x, true)]
    | some (_, .optional) => [(x, true), (x, false)]
    | none => [(x, false)]

-- coverage: 2.2.18 | structures_exact | The affirmative ūrī plus kṛ gati reading supplies a compulsory compound for the temporal ktvā.
-- coverage: 2.2.19 | structures_exact | Exclude a finite verb in the agre paraphrase and pass the indeclinable derivatives to the restrictive rule.
-- coverage: 2.2.20 | structures_exact | Only the svādu ṇamul upapada branch compounds. The independent ktvā and both jointly prescribed agre forms stay free.
-- connects: Panini.Batch.B058 | Panini.Batch.B023 | structures_exact | Distinguish contextual prescription from the event's total offer set before testing the indeclinable restriction.
-- connects: Panini.Batch.B016 | Panini.Batch.B023 | structures_exact | A typed gati supplies the independent particle route for ūrī when the event licenses ktvā.
theorem structures_exact (c : Context) (a b : B058.Event) :
    structures c a b = if B058.prior a b then
      match c with
      | .taste => [(.single .namul, true), (.single .ktva, false)]
      | .first => [(.single .namul, false), (.single .ktva, false), (.finite, false)]
      | .accept => [(.single .ktva, true)]
      else [] := by
  by_cases h : B058.prior a b <;> cases c <;>
    simp only [structures, offers, B058.krForms, B058.sequenceForms, h, true_and, false_and,
      ↓reduceIte] <;> rfl

-- coverage: 3.4.24 | loss_of_origin | The complete single-gerund set for agre matches the two seasoning alternatives but both prescriptions are local here.
-- coverage: 3.4.26 | loss_of_origin | Pooling the independent ktvā with the svādu prescription incorrectly removes the compulsory ṇamul compound.
theorem loss_of_origin (a b : B058.Event) (h : B058.prior a b) :
    let taste := offers a b .taste
    let first := offers a b .first
    taste.filterMap singleEnding = first.filterMap singleEnding ∧
    prescribed .taste taste ≠ prescribed .first first ∧
    joining .taste (taste.filterMap singleEnding) (.single .namul) = none ∧
    joining .taste (prescribed .taste taste) (.single .namul) =
      some (.tatpurusa, .required) := by
  simp only [offers, B058.krForms, B058.sequenceForms, h, true_and, ↓reduceIte]
  decide

/-- Canonical example spellings from the commentary, ending before
the continuation. We report one nasal spelling and display word breaks.
We take bhuj and the kṛ alternants as given. The joined affirmative
ktvā case is realized with lyap. No general sound derivation is claimed. -/
def spell (c : Context) (p : B058.Realization × Bool) : List String :=
  let left := match c with
    | .taste => if p.2 then "svāduṅ" else "svāduṃ"
    | .first => "agre"
    | .accept => "ūrī"
  let combine := fun right => if p.2 then [left ++ right] else [left, right]
  match p.1 with
  | .single .namul => combine (if c = .first then "bhojam" else "kāram")
  | .single .ktva => combine (if c = .first then "bhuktvā" else if p.2 then "kṛtya" else "kṛtvā")
  | .finite => combine "bhuṅkte"
  | _ => []

def forms (c : Context) (a b : B058.Event) := (structures c a b).map (spell c)

/-- An inverse test on a displayed sequence, independent of lexical
lookups. It excludes combinations made by swapping joining decisions. -/
theorem one_word (c : Context) (a b : B058.Event) (x : String) :
    [x] ∈ forms c a b ↔ B058.prior a b ∧
      ((c = .taste ∧ x = "svāduṅkāram") ∨ (c = .accept ∧ x = "ūrīkṛtya")) := by
  rw [forms, structures_exact]
  by_cases h : B058.prior a b <;> cases c <;> simp [h, spell] <;> rfl

private def sample (x y : String) : Input :=
  { dep := x, head := y, dependentId := 3, governorId := 7, graph := [(7,3)] }

theorem sample_members :
    passiveSources (sample "brāhmaṇa" "kartavya") = [.tavyat] ∧
    passiveSources (sample "brāhmaṇa" "karaṇīya") = [] ∧
    ((feminine (sample "śāla" "bhañjikā") .object (.breaking .sala true)).map
      Result.members) = [some ("śāla", "bhañjikā")] ∧
    feminine (sample "tāla" "bhañjikā") .object (.breaking .sala true) = [] ∧
    feminine (sample "śāla" "bhañjikā") .object (.breaking .sala false) = [] ∧
    (feminine (sample "ikṣu" "bhakṣikā") .object .debt).map Result.members =
      [none, some ("ikṣu", "bhakṣikā")] ∧
    (feminine (sample "bhavat" "śāyikā") .agent .turn).map Result.members = [none] := by
  decide

theorem sample_words :
    let a : B058.Event := ⟨4,0,1,by decide⟩
    let b : B058.Event := ⟨4,2,3,by decide⟩
    forms .taste a b = [["svāduṅkāram"], ["svāduṃ","kṛtvā"]] ∧
    forms .first a b = [["agre","bhojam"], ["agre","bhuktvā"], ["agre","bhuṅkte"]] ∧
    forms .accept a b = [["ūrīkṛtya"]] ∧ forms .accept b a = [] ∧
    forms .taste a {b with actor := 7} = [] := by
  decide

end Panini.Derivation.RestrictedCompounds
