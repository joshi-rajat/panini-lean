import Panini.Whole.DeclUnique

/-!
# When are the recovered identities determined?

The analyses of the three texts supply lexical evidence for each noun.
The third event may even have names outside the 28-entry inventory,
because only words licensed by the shared pool can survive. We require a
unique referent only after the grammatical number is known. We do not assume the observer,
number of episodes, number of mentions, or controller is known.
-/

namespace Panini.Whole.DeclReferents
open Grammar Certified
open Personal (Party)
open DeclLine (Item)
open DeclRoster (Context party)
open DeclRosterExact (ask ids)
open DeclInfer (Input fill)
open DeclStory (History)
open DeclLexicon (nouns)
open DeclOrders (catalog)

variable {q q' : Input} {b b' : Bool} {r : Context} {w : String} {p p' : Party}
variable {i i' : Gomati.Item} {u n a u' n' a' : Nat} {xs ys : List Item}

/-- Replay inside the full inventory, using the evidence for the nouns
of this line alone. -/
theorem within {us : List ToolRivals.Input}
    (c : DeclSupply.Covers b us (nouns true xs)) (v : DeclStory.Replays r a xs w) :
    ∃ y : DeclProgram.Input, y.items = xs ∧
      w ∈ DeclProgram.run (DeclOrigins.book false) r.plan y (List.range xs.length) := by
  have k := v _ (List.Perm.refl _)
  rw [DeclIntent.expand] at k
  cases xs with
  | nil => exact False.elim k.2
  | cons z zs =>
    let y := DeclIntent.input (ask r a (ids (z :: zs))) z zs
    have m : w ∈ DeclProgram.run (ask r a (ids (z :: zs))).book r.plan y
        (List.range (z :: zs).length) := k.2
    obtain ⟨d,⟨_,s⟩,t⟩ := (DeclProgram.output ..).mp m
    exact ⟨y,rfl,(DeclProgram.output ..).mpr ⟨d,⟨List.Subset.trans
      ((DeclSupply.covered ..).mpr c) (DeclSupply.within ..),s⟩,t⟩⟩

theorem replay (h : History (fill q p) b r w i u n a xs) :
    ∃ y : DeclProgram.Input, y.items = xs ∧
      w ∈ DeclProgram.run (DeclOrigins.book false) r.plan y (List.range xs.length) := by
  obtain ⟨_,_,_,c,v,_⟩ := h
  exact within c v

theorem lexical (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q' p') b' r w i' u' n' a' ys) :
    nouns true xs = nouns true ys := by
  obtain ⟨v,rfl,g⟩ := replay h
  obtain ⟨z,rfl,t⟩ := replay k
  exact (DeclRecover.determine g t).1

theorem numbers (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q' p') b' r w i' u' n' a' ys) :
    DeclRecover.numbers xs = DeclRecover.numbers ys := by
  obtain ⟨v,rfl,g⟩ := replay h
  obtain ⟨z,rfl,t⟩ := replay k
  exact (DeclRecover.determine g t).2.1

/-- Singular, dual and plural forms may refer to different groups.
Different plural populations alone do not distinguish two referents. -/
def Separated (r : Context) := ∀ i ∈ r.facts.participants, ∀ j ∈ r.facts.participants,
    ∀ e ∈ r.names i, e ∈ r.names j →
    Integration.NumberCase.number? (r.pop i) = Integration.NumberCase.number? (r.pop j) → i = j

theorem unshared (d : DeclRefer.Disjoint r) : Separated r :=
  fun i _ j _ e h k _ => d i j e h k

instance (r : Context) : Decidable (Separated r) := by
  unfold Separated
  infer_instance

def Named (r : Context) : Bool → List Item → Prop
  | _,[] => True
  | first,z :: zs => z.focus = party r z.focus.id ∧
      DeclName.name first z ∈ r.names z.focus.id ∧ z.focus.id ∈ r.facts.participants ∧
      Named r false zs

private theorem of_licensed {g : DeclIntent.Request} {first : Bool}
    (names : g.names = r.names) (facts : g.facts = r.facts)
    (t : DeclIntent.Licensed g first ((ids xs).map (party r)) xs) : Named r first xs := by
  induction xs generalizing first with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨k,m,grant,l⟩ := t
    rw [names] at m
    exact ⟨k,m,by rw [← facts]; exact DeclGround.participant grant,ih l⟩

theorem named (h : History (fill q p) b r w i u n a xs) : Named r true xs := by
  obtain ⟨_,_,_,_,v,_⟩ := h
  have t := ((DeclStory.replay ..).mp v).1
  generalize e : ask r a (ids xs) = g at t
  have names : g.names = r.names := by rw [← e]; rfl
  have people : g.people = (ids xs).map (party r) := by rw [← e]; rfl
  rw [people] at t
  exact of_licensed names (by rw [← e]; rfl) t

def mentions (zs : List Item) := zs.map Item.focus

theorem refer (d : Separated r) (first : Bool)
    (m : Named r first xs) (t : Named r first ys)
    (e : nouns first xs = nouns first ys)
    (num : DeclRecover.numbers xs = DeclRecover.numbers ys) : mentions xs = mentions ys := by
  induction xs generalizing first ys with
  | nil => cases ys <;> simp_all [nouns,mentions]
  | cons z zs ih =>
    cases ys with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨k,g⟩ := List.cons.inj e
      have en : DeclName.name first z = DeclName.name first v := k
      obtain ⟨c1,c2⟩ := List.cons.inj num
      have c : Integration.NumberCase.number? z.focus.count =
          Integration.NumberCase.number? v.focus.count := c1
      rw [m.1,t.1] at c
      have id := d z.focus.id m.2.2.1 v.focus.id t.2.2.1 _ m.2.1 (en.symm ▸ t.2.1) c
      have eq := m.1.trans ((congrArg (party r) id).trans t.1.symm)
      change z.focus :: mentions zs = v.focus :: mentions vs
      rw [eq,ih _ m.2.2.2 t.2.2.2 g c2]

theorem head (h : History (fill q p) b r w i u n a xs) : (mentions xs).head? = some p := by
  obtain ⟨_,_,l,_⟩ := h
  cases xs with
  | nil => contradiction
  | cons z zs => exact congrArg some l.1

theorem fixed (d : Separated r)
    (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q' p') b' r w i' u' n' a' ys) :
    p = p' ∧ mentions xs = mentions ys := by
  have eq := refer d true (named h) (named k) (lexical h k) (numbers h k)
  exact ⟨Option.some.inj ((head h).symm.trans ((congrArg List.head? eq).trans (head k))),eq⟩

theorem labeled (h : History (fill q p) b r w i u n a xs) :
    ∀ y ∈ xs, DeclSettle.pass catalog r.facts a DeclChanges.blank
      (DeclChanges.schedule catalog r.facts a) y.focus.id = some y.role := by
  obtain ⟨_,_,_,_,_,s⟩ := h
  obtain ⟨c,f⟩ := DeclChanges.exists_schedule catalog r.facts a (by decide)
  exact s _ c f

private theorem aligned (first : Bool) (m : DeclSettle.Labels)
    (e : mentions xs = mentions ys) (v : nouns first xs = nouns first ys)
    (h : ∀ z ∈ xs, m z.focus.id = some z.role) (k : ∀ z ∈ ys, m z.focus.id = some z.role) :
    xs = ys := by
  induction xs generalizing first ys with
  | nil => cases ys <;> simp_all [mentions]
  | cons z zs ih =>
    cases ys with
    | nil => contradiction
    | cons y us =>
      obtain ⟨a,t⟩ := List.cons.inj e
      obtain ⟨b,f⟩ := List.cons.inj v
      have role : z.role = y.role := Option.some.inj ((h _ List.mem_cons_self).symm.trans
        ((congrArg (fun p : Party => m p.id) a).trans (k _ List.mem_cons_self)))
      have h1 := (DeclName.make_iff first y.focus y.role (DeclName.name first y) z).mpr
        ⟨a,role,b⟩
      have h2 := (DeclName.make_iff first y.focus y.role (DeclName.name first y) y).mpr
        ⟨rfl,rfl,rfl⟩
      have tail := ih false t f (fun z m => h z (List.mem_cons_of_mem _ m))
        (fun z m => k z (List.mem_cons_of_mem _ m))
      rw [Option.some.inj (h1.symm.trans h2),tail]

theorem determined (d : Separated r)
    (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q' p') b' r w i' u' n' a ys) : p = p' ∧ xs = ys := by
  obtain ⟨e,t⟩ := fixed d h k
  exact ⟨e,aligned true _ t (lexical h k) (labeled h) (labeled k)⟩

theorem live {j : Nat} {rg : Loose.Range}
    (h : DeclFactor.get q b r w j = some (p,⟨i,u,rg⟩,(a,xs))) :
    ∃ n, rg.contains n = true := by
  rw [DeclFactor.at_index] at h
  have m := (DeclInfer.member ..).mp (List.mem_of_getElem? h)
  have r0 := ((TripFord.reports ..).mp ((DeclStory.member ..).mp m).1).2.2.1
  cases rg with
  | empty => contradiction
  | single n => exact ⟨n,by simp [Loose.Range.contains]⟩
  | fromN n => exact ⟨n,by simp [Loose.Range.contains]⟩

/-- Fix just the two agents, possibly the same person, and allow
different episode counts, patient guesses and lexical analyses. -/
-- connects: Panini.Whole.DeclUnique | Panini.Whole.DeclRecover | index | The two agents suffice to identify the full report because headwords with numbers determine referents and the last controller determines all their roles.
theorem index (d : Separated r) {j j' : Nat} {rg rg' : Loose.Range}
    (h : DeclFactor.get q b r w j = some (p,⟨i,u,rg⟩,(a,xs)))
    (k : DeclFactor.get q b r w j' = some (p',⟨i',u,rg'⟩,(a,ys)))
    : j = j' := by
  obtain ⟨_,c⟩ := live h
  obtain ⟨_,l⟩ := live k
  have v := (DeclFactor.exact ..).mp ⟨j,rg,h,c⟩
  have z := (DeclFactor.exact ..).mp ⟨j',rg',k,l⟩
  obtain ⟨rfl,rfl⟩ := determined d v z
  obtain ⟨x,t,_⟩ := v
  obtain ⟨y,s,_⟩ := z
  have item : i = i' := by
    have t1 := TripFord.identity (q := fill q p) t.1
    have t2 := TripFord.identity (q := fill q p) s.1
    rw [t.2.1] at t1
    rw [s.2.1] at t2
    exact t1.symm.trans t2
  subst i'
  have e : rg = rg' := (DeclUnique.interval _ _ _ _ h).symm.trans (DeclUnique.interval _ _ _ _ k)
  subst rg'
  exact DeclUnique.unique q b r w h k

def sizePair (m n : Nat) : Context :=
  {DeclStory.twins with pop := fun i => if i == 7 then m else if i == 8 then n else 1}

theorem sizes :
    Separated (sizePair 1 2) ∧ Separated (sizePair 1 3) ∧ Separated (sizePair 2 4) ∧
    ¬Separated (sizePair 3 4) ∧ ¬Separated DeclStory.twins := by decide +kernel

end Panini.Whole.DeclReferents
