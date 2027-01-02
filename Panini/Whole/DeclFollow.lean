import Panini.Whole.TripFord
import Panini.Whole.DeclProgram
import Panini.Whole.DeclSupply

/-!
# The sighting's patient as the first mention in a third clause

Use the two observations of TripFord and one more unspaced text in
DeclProgram. Require the same singular party and the same licensed
masculine headword as in the accusative of FordSight. The role in the
third clause is open. All its further nouns draw on the same list of
name analyses and the same policy for 3.3.120. The plan on overt roles
and the present calendar are independent of the earlier observations.

The chart checks the first nominal while inferring the other mentions,
the new predicate and the adverb. Participant indices do not occur in
its answers. Exchange the recovered first participant's index with the
required index throughout the interpretation, including the controller
of the verb. Subsequent mentions retain their local identity constraints.
There is no additional cross-clause identity or temporal ordering test.
-/

namespace Panini.Whole.DeclFollow
open Batch Certified Grammar
open DeclLine (Frame Item)
open DeclChunk (Tag)
open DeclLexicon (Book Plan Need machine start)
open DeclProgram (Scheduled)
open DeclRepresent (Matches)
open Tense (Calendar Present)
open TripFord (Input Joint)

def book (q : Input) (b : Bool) : Book :=
  DeclSupply.supply b q.names

def Every (bs : Book) (p : Plan) (y : DeclProgram.Input) (w : String) :=
  ∀ order, Scheduled y order → w ∈ DeclProgram.run bs p y order

private theorem every_iff (bs : Book) (p : Plan) (y : DeclProgram.Input) (w : String) :
    Every bs p y w ↔ DeclProgram.Eligible bs p y.items ∧
      w ∈ DeclIdentity.run y.frame y.head y.rest y.adverb y.event y.time := by
  constructor
  · intro h
    exact ((DeclProgram.output ..).mp (h _ (List.Perm.refl _))).2
  · exact fun h _ k => (DeclProgram.output ..).mpr ⟨k,h⟩

/-! ## Reindex all mentions and the actor together -/

private def swap (a b i : Nat) := if i = a then b else if i = b then a else i

private theorem twice (a b i : Nat) : swap a b (swap a b i) = i := by
  unfold swap
  split <;> split <;> simp_all
  all_goals split <;> simp_all

private def party (a b : Nat) (v : Personal.Party) : Personal.Party :=
  ⟨swap a b v.id,v.count⟩

private def mention (a b : Nat) (x : Item) := {x with focus := party a b x.focus}

def exchange (a b : Nat) (y : DeclProgram.Input) : DeclProgram.Input :=
  {y with
    frame := {y.frame with actor := party a b y.frame.actor}
    head := mention a b y.head
    rest := y.rest.map (mention a b)}

private theorem mapped {zs : List Tag} {xs : List Item} (d : Matches zs xs) (a b : Nat) :
    Matches zs (xs.map (mention a b)) := by
  induction zs generalizing xs with
  | nil => cases xs <;> exact d
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Matches] at d
      rw [List.map_cons,Matches]
      exact ⟨d.1,ih d.2⟩

private theorem compatible (a b : Nat) (y : DeclProgram.Input)
    (h : DeclReplay.Compatible y.frame y.head y.rest) :
    let v := exchange a b y
    DeclReplay.Compatible v.frame v.head v.rest := by
  obtain ⟨⟨count,k,j⟩,g⟩ := h
  refine ⟨⟨count ∘ swap a b,?_,?_⟩,?_⟩
  · simp only [Function.comp_apply,exchange,party,twice,k]
  · change ∀ z ∈ y.items.map (mention a b), count (swap a b z.focus.id) = z.focus.count
    intro z m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    simp only [mention,party,twice,j x u]
  · change ∀ z ∈ y.items.map (mention a b),
      z.focus.id = swap a b y.frame.actor.id ↔ z.role = .agent
    intro z m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    rw [show (mention a b x).role = x.role from rfl,← g x u]
    refine ⟨fun eq => ?_,fun eq => congrArg (swap a b) eq⟩
    simpa only [mention,party,twice] using congrArg (swap a b) eq

theorem renumber {bs : Book} {p : Plan} {y : DeclProgram.Input} {w : String}
    (h : Every bs p y w) (a b : Nat) : Every bs p (exchange a b y) w := by
  obtain ⟨v,k⟩ := (every_iff ..).mp h
  obtain ⟨s,t,c,zs,m,d,n,j⟩ := (DeclReplay.exact ..).mp k
  have d' : Matches zs (exchange a b y).items := mapped d a b
  rw [every_iff,DeclReplay.exact]
  refine ⟨?_,s,t,compatible a b y c,zs,m,d',n,j⟩
  obtain ⟨r,l⟩ := DeclLexicon.recover d true
  obtain ⟨r',l'⟩ := DeclLexicon.recover d' true
  unfold DeclProgram.Eligible
  rw [← r',← l',r,l]
  exact v

/-! ## The first transition of the chart -/

private def same (name : String) (z : Tag) :=
  z.body == name && z.gender == .masc && z.num == .sg

def restrict (bs : Book) (p : Plan) (name : String) : DeclState.Machine Tag Need :=
  {machine bs p with step := fun s first z =>
    if first && !(same name z) then none else (machine bs p).step s first z}

private theorem rest (bs : Book) (p : Plan) (name : String) (s : Need) (zs : List Tag) :
    DeclState.allows (restrict bs p name) s false zs =
      DeclState.allows (machine bs p) s false zs := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih =>
    rw [DeclState.allows,DeclState.allows]
    rw [show (restrict bs p name).step s false z = (machine bs p).step s false z by
      simp [restrict]]
    cases (machine bs p).step s false z <;> simp [ih]

theorem allows (bs : Book) (p : Plan) (name : String) (z : Tag) (zs : List Tag) :
    DeclState.allows (restrict bs p name) start true (z :: zs) = true ↔
      (z.body = name ∧ z.gender = .masc ∧ z.num = .sg) ∧
      DeclState.allows (machine bs p) start true (z :: zs) = true := by
  have k : same name z = true ↔ z.body = name ∧ z.gender = .masc ∧ z.num = .sg := by
    simp [same,and_assoc]
  rw [← k,DeclState.allows,DeclState.allows]
  cases h : same name z with
  | false => simp [restrict,h]
  | true =>
    rw [show (restrict bs p name).step start true z = (machine bs p).step start true z by
      simp [restrict,h]]
    cases (machine bs p).step start true z <;> simp [rest]

/-- Ask for the first name and number without fixing the grammatical
role. The requested identity may already occur in a witness. -/
theorem first (bs : Book) (p : Plan) (name w : String) (id : Nat)
    (t : Calendar) (ht : Present t) :
    0 < DeclQuery.count (restrict bs p name) start w ↔
      ∃ y : DeclProgram.Input, y.time = t ∧ y.head.focus = ⟨id,1⟩ ∧
        y.head.body = name ∧ y.head.gender = .masc ∧ Every bs p y w := by
  rw [DeclQuery.positive _ _ t ht]
  constructor
  · rintro ⟨zs,c,e,m,r,h⟩
    cases zs with
    | nil =>
      obtain ⟨_,_,_,_,_,_,d,_⟩ := r
      contradiction
    | cons z zs =>
      obtain ⟨⟨nb,ng,nn⟩,g⟩ := (allows ..).mp h
      have k := (DeclQuery.gets _ _ t ht w _ c e m).mpr ⟨r,g⟩
      obtain ⟨y,u,⟨_,_,_,d⟩,ok⟩ := (DeclProgram.inverse bs p t ht ..).mp k
      change Matches (z :: zs) (y.head :: y.rest) at d
      rw [Matches] at d
      obtain ⟨⟨b,l,_,n⟩,_⟩ := d
      rw [nn] at n
      change y.head.focus.count = 1 at n
      refine ⟨exchange y.head.focus.id id y,u,?_,b.symm.trans nb,l.symm.trans ng,
        renumber ok _ _⟩
      simp [exchange,mention,party,swap,n]
  · rintro ⟨y,u,f,b,l,ok⟩
    obtain ⟨v,j⟩ := (every_iff ..).mp ok
    obtain ⟨_,_,_,zs,m,d,n,r⟩ := (DeclReplay.exact ..).mp j
    obtain ⟨k,a⟩ := DeclLexicon.recover d true
    cases zs with
    | nil => contradiction
    | cons z zs =>
      refine ⟨z :: zs,y.adverb.cue,y.event,m,(DeclInverse.inverse ..).mpr ⟨ht,r⟩,
        (allows ..).mpr ⟨?_,(DeclLexicon.allows ..).mpr ?_⟩⟩
      · rw [Matches] at d
        have one : Nominal.Numbered y.head.focus.count .sg := by rw [f]; rfl
        exact ⟨d.1.1.trans b,d.1.2.1.trans l,Construction.number_unique d.1.2.2.2 one⟩
      · rw [k,a]
        exact v

/-- Use the same word and authorizing analysis in the derivation of
the sighting's object and in the next clause's masculine first entry. -/
def Shared (q : Input) (b : Bool) (x : Trip.Request) (y : DeclProgram.Input) :=
  y.head.focus = q.patient ∧ y.head.gender = .masc ∧
    (∃ a ∈ q.names, FordScene.Licenses b a (y.head.body ++ "a")) ∧
    FordContact.Derives (FordSight.spell (TripFord.seeing q x.lead.owner) y.head.body) q.sight

def follows (q : Input) (b : Bool) (p : Plan) (w : String) :=
  (FordContact.read q.sight).any fun r =>
    decide (0 < DeclQuery.count (restrict (book q b) p r.2) start w)

variable {q : Input} {b : Bool} {i : Gomati.Item} {u n : Nat} {x : Trip.Request}

-- connects: Panini.Whole.FordJoined | Panini.Whole.DeclProgram | follows_iff | The object inferred across the sighting's two contacts fixes the first lexical entry and party in a new unsegmented clause.
theorem follows_iff (j : Joint q b i u n x) (p : Plan) (w : String)
    (t : Calendar) (ht : Present t) :
    follows q b p w = true ↔ ∃ y : DeclProgram.Input,
      Shared q b x y ∧ y.time = t ∧ Every (book q b) p y w := by
  obtain ⟨g,a,h,s,name,l,v,d⟩ := j.2.2
  have eq : s = name ++ "a" := String.ext v.1
  subst s
  have read : FordContact.read q.sight = some (x.lead.owner.item,name) :=
    (FordContact.reader ..).mpr ((FordContact.join_iff ..).mpr d)
  have one : q.patient.count = 1 := g.2.2.2.1
  have f : q.patient = ⟨q.patient.id,1⟩ := (Personal.Party.mk.injEq ..).mpr ⟨rfl,one⟩
  rw [follows,read,Option.any_some,decide_eq_true_eq,first _ _ _ _ q.patient.id t ht]
  constructor
  · rintro ⟨y,k,g,m,r,z⟩
    change y.head.body = name at m
    subst name
    exact ⟨y,⟨g.trans f.symm,r,⟨a,h,l⟩,d⟩,k,z⟩
  · rintro ⟨y,⟨g,r,_,c⟩,k,z⟩
    have other : FordContact.read q.sight = some (x.lead.owner.item,y.head.body) :=
      (FordContact.reader ..).mpr ((FordContact.join_iff ..).mpr c)
    exact ⟨y,k,g.trans f,(Prod.mk.inj (Option.some.inj (other.symm.trans read))).2,r,z⟩

/-- Exhibit the common licensed name in the actual citation words of
the sighting, before the two contacts. It reappears at the head of
the restored lexical list of the third clause. -/
-- connects: Panini.Whole.FordSight | Panini.Whole.DeclLexicon | shared_name | A single input licenses the headword whose accusative enters the joined sighting and whose entry heads the later clause.
theorem shared_name {y : DeclProgram.Input} (j : Joint q b i u n x) (h : Shared q b x y) :
    let e := TripFord.seeing q x.lead.owner
    y.head.focus = e.patient ∧ ∃ a ∈ q.names, ∃ s,
      FordScene.Licenses b a s ∧
      (DeclLexicon.nouns true y.items).head? = some (.ordinary s .masc) ∧
      FordSight.spell e y.head.body ∈ FordSight.clause e s ∧
      q.sight ∈ FordContact.join (FordSight.spell e y.head.body) := by
  obtain ⟨f,g,⟨a,k,l⟩,d⟩ := h
  obtain ⟨r,m⟩ := FordScene.ready ((FordScene.selection ..).mpr ⟨a,k,l⟩)
  have eq : y.head.body = r := String.ext (List.append_cancel_right
    (show y.head.body.data ++ ['a'] = r.data ++ ['a'] from m.1))
  subst r
  refine ⟨f,a,k,_,l,?_,(FordSight.clause_iff ..).mpr ⟨j.2.2.1,_,m,rfl⟩,
    (FordContact.join_iff ..).mpr d⟩
  simp [DeclLexicon.nouns,DeclProgram.Input.items,DeclLine.base,g]

def supports (q : Input) (b : Bool) (p : Plan) (w : String) (i : Gomati.Item) (u n : Nat) :=
  TripFord.supports q b i u n && follows q b p w

def accept (q : Input) (b : Bool) (p : Plan) (w : String) :=
  !(TripFord.read q b).isEmpty && follows q b p w

def History (q : Input) (b : Bool) (p : Plan) (w : String) (t : Calendar)
    (i : Gomati.Item) (u n : Nat) :=
  ∃ x y, Joint q b i u n x ∧ Shared q b x y ∧ y.time = t ∧ Every (book q b) p y w

-- connects: Panini.Whole.TripFord | Panini.Whole.DeclProgram | complete | Each proposed bearer and episode count must replay with the recovered sighting object as the first party of the additional clause.
theorem complete (q : Input) (b : Bool) (p : Plan) (w : String) (i : Gomati.Item)
    (u n : Nat) (t : Calendar) (ht : Present t) :
    supports q b p w i u n = true ↔ History q b p w t i u n := by
  rw [supports,Bool.and_eq_true,TripFord.complete]
  constructor
  · rintro ⟨⟨x,j⟩,f⟩
    obtain ⟨y,k⟩ := (follows_iff j p w t ht).mp f
    exact ⟨x,y,j,k⟩
  · rintro ⟨x,y,j,k⟩
    exact ⟨⟨x,j⟩,(follows_iff j p w t ht).mpr ⟨y,k⟩⟩

private theorem someTrip (q : Input) (b : Bool) :
    (!(TripFord.read q b).isEmpty) = true ↔ ∃ i u n, TripFord.supports q b i u n = true := by
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨⟨i,u,r⟩,g⟩ := List.exists_mem_of_ne_nil _ h
    have v : ∃ n, r.contains n = true := by
      have a := ((TripFord.reports ..).mp g).2.2.1
      cases r with
      | empty => contradiction
      | single n => exact ⟨n,by simp [Loose.Range.contains]⟩
      | fromN n => exact ⟨n,by simp [Loose.Range.contains]⟩
    obtain ⟨n,k⟩ := v
    exact ⟨i,u,n,List.any_eq_true.mpr ⟨_,g,by simp [k]⟩⟩
  · rintro ⟨_,_,_,k⟩
    obtain ⟨_,h,_⟩ := List.any_eq_true.mp k
    exact List.ne_nil_of_mem h

/-- No bearer, episode count, verb, nominal roles, word cuts or
schedule of contacts for the new line are input to this test. -/
-- connects: Panini.Whole.TripFord | Panini.Whole.DeclProgram | exact | One shared licensed name and the actual singular patient link the three observations at every permitted order of the third clause.
theorem exact (q : Input) (b : Bool) (p : Plan) (w : String) (t : Calendar) (ht : Present t) :
    accept q b p w = true ↔ ∃ i u n, History q b p w t i u n := by
  simp only [accept,Bool.and_eq_true,someTrip,← complete q b p w _ _ _ t ht,
    supports,Bool.and_eq_true,exists_and_right]

/-! ## Is a separately accepted third clause compatible? -/

variable {p : Plan} {w : String} {y : DeclProgram.Input} {o : List Nat}

private theorem enlarge (h : w ∈ DeclProgram.run (book q b) p y o) :
    w ∈ DeclProgram.run (DeclOrigins.book false) p y o := by
  obtain ⟨k,⟨d,r⟩,m⟩ := (DeclProgram.output ..).mp h
  exact (DeclProgram.output ..).mpr ⟨k,⟨List.Subset.trans d (DeclSupply.within ..),r⟩,m⟩

/-- Within the finite inventory a single successful analysis suffices.
An alternative segmentation or role assignment cannot repair a wrong
first headword or a nonsingular mention. -/
-- connects: Panini.Whole.DeclRecover | Panini.Whole.FordContact | compare | One full derivation exposes the three nominal fields needed for the cross-clause test regardless of ambiguous roles.
theorem compare {name : String} (a : FordContact.read q.sight = some (i,name))
    (h : w ∈ DeclProgram.run (book q b) p y o) :
    follows q b p w = true ↔ y.head.body = name ∧ y.head.gender = .masc ∧
      y.head.focus.count = 1 := by
  have t := ((DeclProgram.complete ..).mp h).2.2.2.2.1
  rw [follows,a,Option.any_some,decide_eq_true_eq,first _ _ _ _ y.head.focus.id y.time t]
  constructor
  · rintro ⟨z,_,f,k,g,r⟩
    obtain ⟨e,n,_⟩ := DeclRecover.determine (enlarge h) (enlarge (r _ (List.Perm.refl _)))
    simp only [DeclProgram.Input.items,DeclLexicon.nouns,DeclLine.base,if_true,
      List.cons.injEq,Nouns.Entry.ordinary.injEq] at e
    have m := congrArg String.data e.1.1
    simp only [String.data_append] at m
    have j : y.head.body = z.head.body := String.ext (List.append_cancel_right m)
    simp only [DeclRecover.numbers,DeclProgram.Input.items,List.map_cons,List.cons.injEq,f] at n
    have one : Nominal.Numbered y.head.focus.count .sg := (Nominal.column ..).mp n.1
    exact ⟨j.trans k,e.1.2.trans g,one⟩
  · rintro ⟨k,g,m⟩
    exact ⟨y,rfl,(Personal.Party.mk.injEq ..).mpr ⟨rfl,m⟩,k,g,
      (every_iff ..).mpr ((DeclProgram.output ..).mp h).2⟩

/-! As in TripFord, a recorded bearer sees avatāra. The pool now
also licenses avastāra. In the new utterance switch which word comes
first, keeping the two parties and their counts fixed. -/

def sample : Input :=
  {trip := "gomatīpprakṛtyabhojaṃbhojav̐vrajati",
   sight := "gomattyavatārampaśyati",school := .unrestricted,
   records := [("go",4,.ordinary)],names := [FordScene.river,FordScene.other],
   event := 8,calendar := (PresentGrade.sample .see).time,patient := ⟨7,1⟩}

def third (s t : String) : DeclProgram.Input :=
  ⟨⟨10,sample.patient⟩,⟨sample.patient,.agent,s,.masc⟩,[⟨⟨9,1⟩,.object,t,.masc⟩],
    FordAdverb.here,.see,sample.calendar⟩

theorem separate :
    TripFord.supports sample true .cow 4 2 = true ∧
    FordContact.read sample.sight = some (.cow,"avatār") ∧
    "avatārovastāramatrapaśyati" ∈ DeclProgram.run (book sample true) .pair
      (third "avatār" "vastār") [1,0] ∧
    "avastārovatāramatrapaśyati" ∈ DeclProgram.run (book sample true) .pair
      (third "avastār" "vatār") [0,1] := by decide +kernel

theorem contrast :
    accept sample true .pair "avatārovastāramatrapaśyati" = true ∧
    accept sample true .pair "avastārovatāramatrapaśyati" = false := by
  obtain ⟨s,r,h,j⟩ := separate
  have k := (someTrip sample true).mpr ⟨_,_,_,s⟩
  have u := (compare r h).mpr ⟨rfl,rfl,rfl⟩
  have v : follows sample true .pair "avastārovatāramatrapaśyati" ≠ true :=
    fun e => (by decide : "avastār" ≠ "avatār") ((compare r j).mp e).1
  simp only [accept,k,u,← Bool.not_eq_true,v,not_false_eq_true,Bool.true_and,and_self]

end Panini.Whole.DeclFollow
