import Panini.Whole.Lexical

/-!
# Case distinctions with the same noun and number

For each family at fixed grammatical number, any two rows give either
identical lists of spellings or disjoint lists. The result includes the
two alternatives for rājan's locative and both short-a ablative outcomes.
-/

namespace Panini.Whole.Contrast
open Batch Grammar Nouns Integration
open B063 (Case Count)
open Derivation.StemAlternation (Lexeme forms)

inductive Kind where
  | ordinary (g : Paradigm.Gender)
  | alternating
  deriving DecidableEq

def kind : Entry → Kind
  | .ordinary _ g => .ordinary g
  | .alternating _ => .alternating

def key (b : Kind) (n : Count) (c : Case) : Case :=
  match n,c with
  | .du,.acc => .nom
  | .du,.dat | .du,.abl => .instr
  | .du,.loc => .gen
  | .pl,.abl => .dat
  | _,.acc => if b = .ordinary .neuter then .nom else .acc
  | .sg,.gen => if b = .alternating then .abl else .gen
  | _,_ => c

def Matrix (b : Kind) (n : Count) (f : Case → List String) :=
  ∀ c ∈ Cases.allCases, ∀ d ∈ Cases.allCases,
    (key b n c = key b n d → f c = f d) ∧
    (∀ w ∈ f c, w ∈ f d → key b n c = key b n d)

instance (b : Kind) (n : Count) (f : Case → List String) : Decidable (Matrix b n f) := by
  unfold Matrix
  infer_instance

theorem short (g : Paradigm.Gender) (live : Bool) (n : Count) :
    Matrix (.ordinary g) n (fun c => Paradigm.tails g live c n) := by
  cases g <;> cases live <;> cases n <;> decide +kernel

theorem alternating (r : Lexeme) (n : Count) :
    Matrix .alternating n (fun c => forms r c n) := by
  cases r <;> rename_i a <;> cases a <;> cases n <;> decide +kernel

theorem prefixed (base : String) (g : Paradigm.Gender) (n : Count) :
    Matrix (.ordinary g) n (fun c => Paradigm.forms base g c n) := by
  intro c hc d hd
  obtain ⟨e,r⟩ := short g (Retroflex.nasalAfter base == 'R') n c hc d hd
  constructor
  · intro h
    simp only [Paradigm.forms,e h]
  · intro w a b
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp b
    have same : t = u := by
      have h := congrArg String.data eq
      simp only [String.data_append,List.append_cancel_left_eq] at h
      exact String.ext h
    exact r u hu (same ▸ ht)

def table (s : Bool) (e : Entry) (k : Nat) (c : Case) :=
  (inflect s).outputs ⟨e,c,k⟩

theorem ordinary (s : Bool) {x base : String} (g : Paradigm.Gender) (k : Nat) (n : Count)
    (hb : Nominal.BaseOf x base) (hn : Nominal.Numbered k n) (c : Case) :
    table s (.ordinary x g) k c = Paradigm.forms base g c n := by
  simp only [table,Pass.outputs,inflect,run,List.map_map,Function.comp_def]
  change (Nominal.grammar s).outputs _ = _
  rw [Nominal.agreement]
  simp [Paradigm.derive?,(Nominal.parse_iff _ _).mpr hb,(Nominal.column _ _).mpr hn]

theorem other (s : Bool) (r : Lexeme) (k : Nat) (n : Count)
    (hn : Nominal.Numbered k n) (c : Case) :
    table s (.alternating r) k c = forms r c n := by
  simp only [table,Pass.outputs,inflect,run,List.map_map,Function.comp_def]
  exact Alternating.outputs s ⟨r,c,k⟩ n hn

theorem matrix (s : Bool) (e : Entry) (k : Nat) (n : Count)
    (he : e.Available) (hn : Nominal.Numbered k n) :
    Matrix (kind e) n (table s e k) := by
  cases e with
  | ordinary x g =>
    obtain ⟨b,h⟩ := he
    rw [funext (ordinary s g k n h hn)]
    exact prefixed _ _ _
  | alternating r =>
    rw [funext (other s r k n hn)]
    exact alternating _ _


theorem exists_word (s : Bool) (e : Entry) (k : Nat) (n : Count)
    (he : e.Available) (hn : Nominal.Numbered k n) (c : Case) :
    ∃ w, w ∈ table s e k c := by
  obtain ⟨h,w,v⟩ := ((inflect s).progress ⟨e,c,k⟩).mp
    ⟨he,(Alternating.has_number _).mpr ⟨n,hn⟩⟩
  exact ⟨w,((inflect s).realizes _ _).mpr ⟨h,v⟩⟩

theorem shared (s : Bool) (e : Entry) (k : Nat) (n : Count)
    (he : e.Available) (hn : Nominal.Numbered k n) (c d : Case) :
    (∃ w, w ∈ table s e k c ∧ w ∈ table s e k d) ↔
      key (kind e) n c = key (kind e) n d := by
  obtain ⟨a,b⟩ := matrix s e k n he hn c (Cases.all _) d (Cases.all _)
  constructor
  · rintro ⟨w,h,v⟩
    exact b w h v
  · intro t
    obtain ⟨w,h⟩ := exists_word s e k n he hn c
    exact ⟨w,h,a t ▸ h⟩

-- connects: Panini.Whole.Alternating | Panini.Grammar.Paradigm | agree | At fixed noun and number a single shared spelling forces equality of all alternatives in order.
theorem agree (s : Bool) (e : Entry) (k : Nat) (n : Count)
    (he : e.Available) (hn : Nominal.Numbered k n) (c d : Case) :
    table s e k c = table s e k d ↔
      ∃ w, w ∈ table s e k c ∧ w ∈ table s e k d := by
  constructor
  · intro t
    obtain ⟨w,h⟩ := exists_word s e k n he hn c
    exact ⟨w,h,t ▸ h⟩
  · intro t
    exact (matrix s e k n he hn c (Cases.all _) d (Cases.all _)).1
      ((shared s e k n he hn c d).mp t)

theorem analyze (e : Entry) (n : Count) (he : e.Available) (c d : Case) :
    (∃ w, (e,c,n) ∈ Unknown.identify w ∧ (e,d,n) ∈ Unknown.identify w) ↔
      key (kind e) n c = key (kind e) n d := by
  have m (a : Case) (w : String) :
      w ∈ table false e (Lexical.representative n) a ↔ (e,a,n) ∈ Unknown.identify w := by
    rw [Unknown.identify_iff,table,Nouns.reverse]
    constructor
    · rintro ⟨i,u,b⟩
      obtain rfl := Construction.number_unique u (Lexical.represents n)
      exact b
    · exact fun h => ⟨n,Lexical.represents _,h⟩
  simp only [← m,shared false e _ n he (Lexical.represents n)]

end Panini.Whole.Contrast
