import Panini.Whole.AddressWord
import Panini.Whole.ProtectedO
import Panini.Certified.Sibilants

/-!
# A call in its own turn, through the audible v of av

The short-a, pausal word generator cannot spell a short-u stem. Transfer
the discourse interpretation and the numbered citation before spelling.
Project one speech turn from the acts on individual nominal tokens.
A mention on this turn and a call on another do not jointly count.
Āmantrita applies to the whole addressed word even in the dual. Only
the singular su can cause the o consumed by the junction.

Unlike ProtectedO we start before number and address resolution and
continue into the tripādī. Unlike RuGlide this v comes from o, with
no ru or special particle substitution. Locate the site on the actual
output, at the end of the preserved stem material. Neither the input
designation nor the lexical class is a switch for v loss.

Kāśikā on the appeal and on particles, Nyāsa on the causal sambuddhi,
Laghu-Siddhānta-Kaumudī on viṣṇo iti, viṣṇa iti and viṣṇaviti
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.16.htm
Kāśikā and Nyāsa on the light glide and the three realizations,
Bālamanoramā on why a newly exposed a + i does not undergo guṇa again
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm

Scope inherits the regular graded masculine short-u and o-particle
analyses of ProtectedO, its three right words and register of iti.
The body excludes the final vowel. Lexical analysis, original quantity,
token identity, ordinary cardinal count and discourse acts are supplied.
A weak v is audibly distinguished, not a different orthography. Stop
at 8.3.19. No remote calls, pluta, pitch, metre or further treatment of
the following word. Failure excludes this derivation only.
-/

namespace Panini.Whole.AddressEdge

open Certified Integration
open Batch.B063 (Count)
open Batch.B126 (Phone)
open ProtectedO (Next)
open Sibilants (Letter lit)

structure Scene where
  turn : Nat
  token : Nat
  count : Nat
  events : List (Nat × Genitives.Act × Nat)

def graph (s : Scene) : Address.Acts :=
  ⟨s.token, (s.events.filter (fun e => e.1 == s.turn)).map Prod.snd⟩

def Called (s : Scene) : Prop := (s.turn,.call,s.token) ∈ s.events

theorem projected (s : Scene) : Genitives.Addressee (graph s) ↔ Called s := by
  simp [Genitives.Addressee, graph, List.mem_map, Called]

/-- Obstruction to taking a completed short-a word and changing its
last letter to o. The same call has to be used earlier. -/
theorem incompatible (x : Address.Input) (u : x.stem.data.getLast? = some 'u')
    (h : Address.History) (w : String) : (h,w) ∉ Address.run x := by
  intro k
  obtain ⟨b,_,⟨⟨_,m⟩,_⟩,_⟩ := (Address.complete ..).mp k
  have eq : x.stem.data = b.data ++ ['a'] := m.1
  simp [eq,List.getLast?_append] at u

def query (s : Scene) (n : Count) : CaseAssignment.Query Address.Acts :=
  ⟨graph s,n,.nom,Nominal.notationOf (Nominal.recorded .nom n)⟩

-- connects: Panini.Whole.Attachment | Panini.Whole.Address | citation | The normalized numbered citation tests the whole word and the actual suffix on the same turn and nominal token.
theorem citation (s : Scene) (n : Count) :
    query s n = Address.call (graph s) n ∧
    (Address.calling (query s n) = true ↔ Called s) ∧
    (Address.singular (query s n) = true ↔ Called s ∧ n = .sg) := by
  have same : query s n = Address.call (graph s) n := by
    unfold query
    rw [(Nominal.recitations .nom n).2.1]
    rfl
  rw [same,Address.admits,Address.single,projected]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

inductive Origin where
  | particle (final : Phone)
  | noun (s : Scene) (shortened : Bool)

def Origin.isParticle : Origin → Bool
  | .particle _ => true
  | .noun .. => false

def Qualified : Origin → Prop
  | .particle p => p = .p .o
  | .noun s short => Called s ∧ s.count = 1 ∧ short = false

/-- Only the whole-word test is made here. A dual can reach ProtectedO
but its ending cannot feed the o-producing grade there. -/
def interpret : Origin → Option ProtectedO.Source
  | .particle p => some (.particle p)
  | .noun s short => (NumberCase.number? s.count).bind fun n =>
    let q := query s n
    if Address.calling q then some (.nominal q.input q.number short) else none

def singularSource : Origin → ProtectedO.Source
  | .particle p => .particle p
  | .noun s short => .nominal (graph s) .sg short

-- connects: Panini.Whole.Address | Panini.Whole.ProtectedO | exposed | The number of the addressed token reaches the guṇa and deletion tests. A plural appeal can be a call without exposing o.
theorem exposed (a : Origin) (r : ProtectedO.Source) :
    interpret a = some r ∧ ProtectedO.Admissible r ↔
      Qualified a ∧ r = singularSource a := by
  cases a with
  | particle p =>
    simp only [interpret,Option.some.injEq,Qualified,singularSource]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨rfl,h⟩
  | noun s short =>
    simp only [interpret,Option.bind_eq_some,Qualified,singularSource]
    constructor
    · rintro ⟨⟨n,hn,g⟩,d⟩
      split at g
      · rename_i c
        obtain rfl := Option.some.inj g
        change _ ∧ n = .sg ∧ short = false at d
        obtain ⟨_,rfl,orig⟩ := d
        exact ⟨⟨((citation s .sg).2.1).mp c,(Nominal.column ..).mp hn,orig⟩,rfl⟩
      · contradiction
    · rintro ⟨⟨c,n,h⟩,rfl⟩
      refine ⟨⟨.sg,(Nominal.column ..).mpr n,?_⟩,(projected s).mpr c,rfl,h⟩
      exact if_pos ((citation s .sg).2.1.mpr c)

structure Input where
  body : List Phone
  origin : Origin
  next : Next
  connected : Bool := true

def Domain (x : Input) := x.connected = true ∧ Qualified x.origin

def request (x : Input) (r : ProtectedO.Source) : ProtectedO.Request :=
  ⟨x.body,r,x.next,x.connected⟩

def earlier (x : Input) :=
  (interpret x.origin).toList.flatMap fun r => ProtectedO.run (request x r)

def Permission (x : Input) (marked : Bool) :=
  if marked then x.origin.isParticle = true ∨ x.next = .iti false
  else x.origin.isParticle = false

def before (x : Input) (b : Bool) :=
  ProtectedO.surface (request x (singularSource x.origin)) b

theorem permits (x : Input) (b : Bool) :
    ProtectedO.Permitted (request x (singularSource x.origin)) b ↔ Permission x b := by
  have e : ProtectedO.particle (singularSource x.origin) = x.origin.isParticle := by
    cases x.origin <;> rfl
  simp only [ProtectedO.Permitted,request,e,Permission]

theorem prior (x : Input) (b : Bool) (w : List Sandhi.Letter) :
    (b,w) ∈ earlier x ↔ Domain x ∧ Permission x b ∧ w = before x b := by
  simp only [earlier,List.mem_flatMap,Option.mem_toList,Option.mem_def,
    ProtectedO.checked,ProtectedO.Reading]
  constructor
  · rintro ⟨r,k,⟨c,d⟩,p,w⟩
    obtain ⟨a,rfl⟩ := (exposed ..).mp ⟨k,d⟩
    exact ⟨⟨c,a⟩,(permits ..).mp p,w⟩
  · rintro ⟨⟨c,a⟩,p,w⟩
    obtain ⟨k,h⟩ := (exposed x.origin _).mpr ⟨a,rfl⟩
    exact ⟨_,k,⟨c,h⟩,(permits ..).mpr p,w⟩

/- The later step reads the three actual phones at the indexed site.
It never searches the stem for some unrelated earlier v. -/
def transfer : Sandhi.Letter → Letter
  | .ordinary p => .plain p
  | .pluta sym => .pluta sym
  | .accessory => .other

inductive Voice where
  | light | full | lost
  deriving DecidableEq

def site (x y z : Letter) (out : List Letter) : Sibilants.Glide :=
  {c := {before := [x],x := y,y := z,out := ⟨out,[z]⟩}}

def result (y : Letter) : Option Voice → List Letter
  | none | some .full => [y]
  | some .light => [.weakV]
  | some .lost => []

def offer (x y z : Letter) (v : Voice) :=
  let q := site x y z (result y (some v))
  if v = .light then Sibilants.soften q else Sibilants.sakalya q

def voices : List Voice := [.light,.full,.lost]

def choices (x y z : Letter) : List (Option Voice) :=
  if y == lit .v && Sibilants.soften (site x y z [y]) then
    (voices.filter (offer x y z)).map some
  else [none]

theorem expanded : choices (lit .a) (lit .v) (lit .i) = voices.map some := by
  have ash : Sibilants.Ash (lit .i) := (Sibilants.ash_iff _).mp (by decide)
  have deferred : Sibilants.soften (site (lit .a) (lit .v) (lit .i) [lit .v]) = true :=
    (Sibilants.exactLight.iff_spec (site (lit .a) (lit .v) (lit .i) [lit .v])).mpr
      ⟨⟨rfl,rfl,ash⟩,.inl ⟨_,rfl,rfl⟩,.inl ⟨rfl,.inl rfl⟩⟩
  have light : offer (lit .a) (lit .v) (lit .i) .light = true :=
    (Sibilants.exactLight.iff_spec (site (lit .a) (lit .v) (lit .i) [.weakV])).mpr
      ⟨⟨rfl,rfl,ash⟩,.inl ⟨_,rfl,rfl⟩,.inl ⟨rfl,.inr rfl⟩⟩
  have full : offer (lit .a) (lit .v) (lit .i) .full = true :=
    (Sibilants.exactSakalya.iff_spec (site (lit .a) (lit .v) (lit .i) [lit .v])).mpr
      ⟨⟨rfl,rfl,ash⟩,⟨_,rfl,rfl⟩,.inl rfl,.inr rfl⟩
  have lost : offer (lit .a) (lit .v) (lit .i) .lost = true :=
    (Sibilants.exactSakalya.iff_spec (site (lit .a) (lit .v) (lit .i) [])).mpr
      ⟨⟨rfl,rfl,ash⟩,⟨_,rfl,rfl⟩,.inl rfl,.inl rfl⟩
  simp [choices,deferred,voices,light,full,lost]

abbrev Trace := Bool × Option Voice
abbrev Word := List Letter

def later (k : Nat) (b : Bool) (w : List Sandhi.Letter) : List (Trace × Word) :=
  let front := (w.take k).map transfer
  match (w.drop k).map transfer with
  | x :: y :: z :: rest =>
    (choices x y z).map fun v => ((b,v),front ++ (x :: (result y v ++ z :: rest)))
  | _ => [((b,none),w.map transfer)]

def run (x : Input) := (earlier x).flatMap fun (b,w) => later x.body.length b w

/- Independent descriptions on the source side. The first alternative
preserves hiatus, the second coalesces o + a. All the others begin
from the unprotected expansion. -/
def Tail (n : Next) : Word :=
  match n with
  | .iti _ => [lit .t,lit .i]
  | .idam => [lit .d,lit .a,lit .m]
  | .atra => [lit .t,lit .r,lit .a]

def audible (x : Input) (b : Bool) (v : Option Voice) : Word :=
  let head := if b then [lit .o,lit x.next.onset] else
    match v with
    | none => [lit .o]
    | some .light => [lit .a,.weakV,lit .i]
    | some .full => [lit .a,lit .v,lit .i]
    | some .lost => [lit .a,lit .i]
  x.body.map Letter.plain ++ (head ++ Tail x.next)

def outcomes (n : Next) (b : Bool) : List (Option Voice) :=
  if b then [none] else if n = .atra then [none] else voices.map some

-- connects: Panini.Whole.ProtectedO | Panini.Certified.Sibilants | after_contact | Only the open expansion exposes a v at this boundary. Every such edge has all three later realizations, even when the initial stem also contains v.
theorem after_contact (x : Input) (b : Bool) :
    later x.body.length b (before x b) =
      (outcomes x.next b).map fun v => ((b,v),audible x b v) := by
  let p := x.body.map Sandhi.Letter.ordinary
  let d := ProtectedO.Contact x.next b ++ x.next.tail
  have e : before x b = p ++ d := List.append_assoc ..
  have t : (before x b).take x.body.length = p := by
    rw [e,show x.body.length = p.length by simp [p],List.take_left]
  have g : (before x b).drop x.body.length = d := by
    rw [e,show x.body.length = p.length by simp [p],List.drop_left]
  have f : p.map transfer = x.body.map Letter.plain := by
    rw [show p = x.body.map Sandhi.Letter.ordinary from rfl,List.map_map]
    rfl
  simp only [later,t,g,f]
  unfold d audible outcomes
  cases h : x.next <;> cases b <;>
    simp only [ProtectedO.Contact,ProtectedO.Next.tail,ProtectedO.Next.onset,
      Bool.false_eq_true,if_true,if_false,reduceCtorEq,
      List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      show ∀ sym, transfer (Sandhi.basic sym) = lit sym from fun _ => rfl,expanded] <;> rfl

def Moves (n : Next) (b : Bool) (v : Option Voice) :=
  (v = none ∧ (b = true ∨ n = .atra)) ∨
    (v ≠ none ∧ b = false ∧ n ≠ .atra)

theorem moves_iff (n : Next) (b : Bool) (v : Option Voice) :
    v ∈ outcomes n b ↔ Moves n b v := by
  cases v with
  | none => cases b <;> cases n <;> simp [outcomes,Moves]
  | some a => cases a <;> cases b <;> cases n <;> simp [outcomes,Moves,voices]

def Reading (x : Input) (t : Trace) (w : Word) :=
  Domain x ∧ Permission x t.1 ∧ Moves x.next t.1 t.2 ∧
    w = audible x t.1 t.2

theorem continues (x : Input) (b : Bool) (w : List Sandhi.Letter)
    (h : (b,w) ∈ earlier x) :
    ∃ v z, ((b,v),z) ∈ run x ∧ ((b,v),z) ∈ later x.body.length b w := by
  have v := (prior x b w).mp h
  obtain ⟨a,k⟩ : ∃ a, a ∈ outcomes x.next b := by
    cases b <;> cases x.next <;> simp [outcomes,voices]
  have l : ((b,a),audible x b a) ∈ later x.body.length b w := by
    rw [v.2.2,after_contact]
    exact List.mem_map.mpr ⟨a,k,rfl⟩
  exact ⟨_,_,List.mem_flatMap.mpr ⟨(b,w),h,l⟩,l⟩

-- connects: Panini.Whole.ProtectedO | Panini.Certified.Sibilants | checked | The turn, number and original vowel decide whether optional protection or a later v treatment supplies each complete pronunciation.
theorem checked (x : Input) (t : Trace) (w : Word) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨b,v⟩
  simp only [run,List.mem_flatMap,Prod.exists,prior]
  constructor
  · rintro ⟨u,_,⟨d,p,rfl⟩,h⟩
    rw [after_contact] at h
    obtain ⟨a,k,g⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at g
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := g
    exact ⟨d,p,(moves_iff ..).mp k,rfl⟩
  · rintro ⟨d,p,m,rfl⟩
    refine ⟨b,_,⟨d,p,rfl⟩,?_⟩
    rw [after_contact]
    exact List.mem_map.mpr ⟨v,(moves_iff ..).mpr m,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  constructor
  · intro d
    have a : ∃ b, Permission x b := by
      cases h : x.origin.isParticle with
      | true => exact ⟨true,.inl h⟩
      | false => exact ⟨false,h⟩
    obtain ⟨b,k⟩ := a
    obtain ⟨v,w,u,_⟩ := continues x b _ ((prior ..).mpr ⟨d,k,rfl⟩)
    exact ⟨_,_,(checked ..).mp u⟩
  · rintro ⟨_,_,d,_⟩
    exact d

def grammar : Pass Input Trace Word := ⟨Domain,Reading,run,checked,progress⟩

/-- Every stem including its internal v is preserved verbatim. Dropping
the later v leaves a i. This tests the actual string without its trace. -/
theorem deletion_iff (x : Input) :
    x.body.map Letter.plain ++ (lit .a :: lit .i :: Tail x.next) ∈ grammar.outputs x ↔
      Domain x ∧ x.origin.isParticle = false ∧ x.next ≠ .atra := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨b,v⟩,d,k,m,e⟩
    change Permission x b at k
    change Moves x.next b v at m
    change _ = audible x b v at e
    have e' := List.append_cancel_left e
    cases b with
    | true => simp [lit] at e'
    | false =>
      rcases m with ⟨rfl,_⟩ | ⟨_,_,n⟩
      · simp [lit] at e'
      · exact ⟨d,k,n⟩
  · rintro ⟨d,k,n⟩
    exact ⟨(false,some .lost),d,k,.inr ⟨by decide,rfl,n⟩,rfl⟩

/-- Two designation proposals, then at most three pronunciations only
on the open route. No iteration after the tripādī. -/
theorem size (x : Input) (d : Domain x) :
    (run x).length =
      if x.origin.isParticle then 1 else if x.next = .atra then 1
      else if x.next = .iti false then 4 else 3 := by
  let q := request x (singularSource x.origin)
  have init := (exposed x.origin _).mpr ⟨d.2,rfl⟩
  have ok : ProtectedO.Domain q := ⟨d.1,init.2⟩
  have eq : earlier x = ProtectedO.run q := by
    rw [earlier,init.1]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have branch (b : Bool) : ProtectedO.branch q b =
      if ProtectedO.select q b then some (b,before x b) else none := by
    rw [ProtectedO.branch,ProtectedO.span_eq q b ok]
    split <;> rfl
  have a : ProtectedO.select q true = true ↔
      x.origin.isParticle = true ∨ x.next = .iti false :=
    (ProtectedO.select_iff q true ok).trans (permits x true)
  have f : ProtectedO.select q false = true ↔ x.origin.isParticle = false :=
    (ProtectedO.select_iff q false ok).trans (permits x false)
  rw [run,eq,ProtectedO.run,if_pos ((ProtectedO.exposed_iff q).mpr ok)]
  simp only [List.filterMap_cons,List.filterMap_nil,branch,a,f]
  cases h : x.origin.isParticle <;> by_cases k : x.next = .iti false <;>
    simp [k,after_contact,outcomes,voices]
  all_goals split <;> rfl

/-- Even allowing both stages to vary, a final particle has exactly
the protected pronunciation. Its no-loss property does not follow just
from the sound o, which is present in the vocative as well. -/
theorem particle_iff (x : Input) (h : x.origin.isParticle = true) (w : Word) :
    w ∈ grammar.outputs x ↔ Domain x ∧ w = audible x true none := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨b,v⟩,d,k,m,e⟩
    change Permission x b at k
    change Moves x.next b v at m
    cases b with
    | false => simp [Permission,h] at k
    | true =>
      have j : v = none := by simpa [Moves] using m
      subst v
      exact ⟨d,e⟩
  · rintro ⟨d,rfl⟩
    exact ⟨(true,none),d,.inl h,.inl ⟨rfl,.inl rfl⟩,rfl⟩

theorem bound (x : Input) :
    (run x).length ≤ 4 ∧ (0 < (run x).length ↔ Domain x) := by
  refine ⟨?_,List.length_pos_iff.trans (grammar.productive x).symm⟩
  by_cases d : Domain x
  · rw [size x d]
    split <;> repeat' first | decide | split
  · have e : run x = [] := by
      apply Classical.byContradiction
      exact fun ne => d ((grammar.productive x).mpr ne)
    simp [e]

namespace Examples

def appeal : Scene := ⟨3,7,1,[(2,.call,7),(3,.mention,7),(3,.call,7)]⟩

def visnu (n : Next) : Input :=
  ⟨[.p .v,.p .i,.p .«ṣ»,.p .«ṇ»],.noun appeal false,n,true⟩

def aho (n : Next) : Input := ⟨[.aa,.p .h],.particle (.p .o),n,true⟩

theorem pronunciations :
    grammar.outputs (visnu (.iti false)) =
      [[lit .v,lit .i,lit .«ṣ»,lit .«ṇ»,lit .o,lit .i,lit .t,lit .i],
       [lit .v,lit .i,lit .«ṣ»,lit .«ṇ»,lit .a,.weakV,lit .i,lit .t,lit .i],
       [lit .v,lit .i,lit .«ṣ»,lit .«ṇ»,lit .a,lit .v,lit .i,lit .t,lit .i],
       [lit .v,lit .i,lit .«ṣ»,lit .«ṇ»,lit .a,lit .i,lit .t,lit .i]] ∧
    grammar.outputs (aho (.iti false)) =
      [[.plain .aa,lit .h,lit .o,lit .i,lit .t,lit .i]] ∧
    grammar.outputs (visnu .atra) =
      [[lit .v,lit .i,lit .«ṣ»,lit .«ṇ»,lit .o,lit .t,lit .r,lit .a]] := by
  exact ⟨rfl,rfl,rfl⟩

def otherTurn : Scene :=
  {appeal with events := [(2,.call,7),(3,.mention,7),(3,.call,8)]}

theorem controls :
    run {visnu .idam with origin := .noun otherTurn false} = [] ∧
    run {visnu .idam with origin := .noun {appeal with count := 2} false} = [] ∧
    run {visnu .idam with origin := .noun appeal true} = [] ∧
    (run (visnu (.iti true))).length = 3 ∧
    (run (visnu .idam)).length = 3 ∧
    run {aho .idam with origin := .particle (.p .u)} = [] ∧
    run {aho .atra with connected := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Panini.Whole.AddressEdge
