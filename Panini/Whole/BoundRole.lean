import Panini.Whole.LimitJoin
import Panini.Whole.NeuterEnd
import Panini.Certified.Consonants

/-!
# A spatial extent before a stop

LimitJoin takes a boundary reading as input and stops with an effective
ending. Here a finite survey along the selected direction supplies that
reading. For each landmark token the data record the ranks at which a
property holds, from rank zero towards the landmark. Interior points are
required and the point at the landmark distinguishes the two readings.
Reports for another landmark do not count. This is one discrete model of
a fully surveyed spatial extent. It is not a theory of vague limits or
an inference from missing observations in an incomplete survey.

The particle comes first. Use an ordinary singular short-a place name
with one of the indicated consonant initials, an independently analysed
dependency graph and the outer first singular of LimitJoin. The name,
its location and the neighbouring word are supplied analyses. No special
stems, internal retention, other numbers, accent, pauses or doubling.
The next pada is provided as a segmented k/t/p/g/d/b and the rest in IAST.
Write a space after the separate particle, none at the sound contact.

Kāśikā, Nyāsa and Bālamanoramā on directional scope and inclusion
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.88.htm
The two Pāṭaliputra constructions in Kāśikā 2.1.13 (page 2.1.12)
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.12.htm
The active am replaces the outer ending. Use the pronounced am for
pūrvarūpa, without reassigning accusative to the external noun.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm
The separate noun keeps ṅasi → āt, with coalescence and word-final jaś.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
Only the contact layer of NeuterEnd is shared. Continue its result
through the optional word-final nasal correspondence.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.BoundRole

open Batch Certified
open B200 (Segment)
open NeuterEnd (Stop Effect Edge onset)

structure Input where
  particle : LimitJoin.Particle
  left : Nat
  right : Nat
  links : B018.Dependencies
  stem : String
  rank : Nat
  reports : List (Nat × Nat)
  next : Stop
  rest : String

def Seen (x : Input) (k : Nat) := (x.right,k) ∈ x.reports

def Span (x : Input) (b : B017.Boundary) :=
  0 < x.rank ∧ ∀ k, Seen x k ↔
    (k < x.rank ∨ (b = .inclusive ∧ k = x.rank))

def ranks (x : Input) :=
  (x.reports.filter (fun z => z.1 == x.right)).map Prod.snd

theorem observed (x : Input) (k : Nat) : k ∈ ranks x ↔ Seen x k := by
  simp [ranks,List.mem_map,Seen]

def survey (x : Input) : Bool :=
  decide (0 < x.rank) && (List.range x.rank).all (ranks x).contains &&
    (ranks x).all (fun k => decide (k ≤ x.rank))

def reading (x : Input) : B017.Boundary :=
  if (ranks x).contains x.rank then .inclusive else .exclusive

theorem survey_iff (x : Input) (b : B017.Boundary) :
    survey x = true ∧ reading x = b ↔ Span x b := by
  have endAt : (ranks x).contains x.rank = true ↔ Seen x x.rank := by
    rw [List.contains_iff,observed]
  simp only [survey,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,List.contains_iff,observed,reading,Span]
  constructor
  · rintro ⟨⟨⟨p,l⟩,u⟩,rfl⟩
    refine ⟨p,fun k => ⟨fun seen => ?_,?_⟩⟩
    · rcases Nat.lt_or_eq_of_le (u k seen) with h | rfl
      · exact .inl h
      · exact .inr ⟨if_pos (endAt.mpr seen),rfl⟩
    · rintro (h|⟨h,rfl⟩)
      · exact l k h
      · split at h
        · exact endAt.mp (by assumption)
        · contradiction
  · rintro ⟨p,h⟩
    refine ⟨⟨⟨p,fun k a => (h k).mpr (.inl a)⟩,fun k a => ?_⟩,?_⟩
    · rcases (h k).mp a with l|⟨_,e⟩
      · exact Nat.le_of_lt l
      · exact Nat.le_of_eq e
    · cases b <;> simp [observed,h]

def initials := ['p','k','t','b','g','d','n','v','s','m']

def gate (x : Input) :=
  survey x && x.stem.toList.head?.any initials.contains

def request (x : Input) (b : B017.Boundary) : LimitJoin.Input :=
  ⟨x.particle,.limit b,x.stem,.sg,x.left,x.right,x.links⟩

def Support (x : Input) (b : B017.Boundary) :=
  Span x b ∧ (∃ c t, x.stem.toList = c :: t ∧ c ∈ initials) ∧
  x.particle = .ang ∧ x.left ≠ x.right ∧
  ((x.right,x.left) ∈ x.links ∨ (x.left,x.right) ∈ x.links) ∧
  ∃ f, x.stem.toList = f ++ ['a']

def Domain (x : Input) := ∃ b, Support x b

theorem support_iff (x : Input) (b : B017.Boundary) :
    Support x b ↔ gate x = true ∧ LimitJoin.Domain (request x (reading x)) ∧
      reading x = b := by
  have head (s : List Char) : s.head?.any initials.contains = true ↔
      ∃ c t, s = c :: t ∧ c ∈ initials := by cases s <;> simp
  simp [Support,← survey_iff,gate,head,LimitJoin.Domain,LimitJoin.Compatible,
    LimitJoin.Linked,LimitJoin.Short,request,and_assoc,and_left_comm,and_comm]

/-- The direct-neuter selector cannot be used for this ablative, even
when the place name itself is neuter. -/
theorem obstruction (i : NeuterEnd.Input) (h : i.c = .abl) :
    NeuterEnd.grammar.run i = [] := by
  by_cases run : NeuterEnd.grammar.run i = []
  · exact run
  have d := ((NeuterEnd.progress i).mp run).1
  simp [NeuterEnd.Direct,h] at d

def long : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩

def voiceSite (s : Stop) : ConsonantChoice.Contact :=
  {x := .t,right := [onset s],out := .d}

def bare (s : String) := String.mk s.toList.dropLast

/-- Only the previously emitted ending is consulted here. -/
def prepare (s a : String) (next : Stop) : Option Edge :=
  if a = "am" && Sandhi.accusative (NeuterEnd.joinAm .ordinary) then
    some ⟨("ā" ++ s).toList,.m,next⟩
  else if a = "āt" && Sandhi.homogeneous long &&
      ConsonantChoice.finalVoiced (voiceSite next) then
    some ⟨("ā " ++ bare s ++ "ā").toList,.d,next⟩
  else none

theorem prepared (s : String) (o : Stop) :
    prepare s "am" o = some ⟨("ā" ++ s).toList,.m,o⟩ ∧
    prepare s "āt" o = some ⟨("ā " ++ bare s ++ "ā").toList,.d,o⟩ := by
  have am := (Sandhi.exactAm.iff_spec (NeuterEnd.joinAm .ordinary)).mpr
    ⟨rfl,by unfold Sandhi.Ak; decide,rfl,rfl,.inl rfl⟩
  have aa := (Sandhi.exactHomogeneous.iff_spec long).mpr
    ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have j := (ConsonantChoice.exactFinalVoiced.iff_spec (voiceSite o)).mpr
    ⟨rfl,.inr (.inr (.inr (.inl ⟨by simp [voiceSite],rfl⟩)))⟩
  simp [prepare,am,aa,j]

def initial : Stop → String
  | .k => "k" | .t => "t" | .p => "p"
  | .g => "g" | .d => "d" | .b => "b"

def partner : Stop → Segment
  | .k | .g => .bare .«ṅ»
  | .t | .d => .bare .n
  | .p | .b => .bare .m

def nasalText : Segment → String
  | .bare .«ṅ» => "ṅ"
  | .bare .n => "n"
  | .bare .m => "m"
  | _ => "ṃ"

def nasalTest (o : Stop) (z : Segment) :=
  Consonants.wordNasal ⟨.anusvara,onset o,true,true,z⟩

theorem nasal_iff (o : Stop) (z : Segment) :
    nasalTest o z = true ↔ z = .anusvara ∨ z = partner o := by
  rw [nasalTest,Consonants.exactFinalAnusvara.iff_spec]
  cases o <;> simp [Consonants.wordNasalSpec,Consonants.NasalPartner,onset,partner]

def nasals (o : Stop) :=
  [Segment.anusvara,.bare .«ṅ»,.bare .n,.bare .m].filter (nasalTest o)

private theorem nasal_table (o : Stop) : nasals o = [.anusvara,partner o] := by
  have test (z : Segment) :
      nasalTest o z = decide (z = .anusvara ∨ z = partner o) :=
    Bool.eq_iff_iff.mpr (by simp [nasal_iff])
  unfold nasals
  rw [show nasalTest o = _ from funext test]
  cases o <;> rfl

def surface (e : Edge) (rest : String) : List (Effect × String) :=
  let (a,w) := NeuterEnd.issue e
  let next := initial e.next ++ rest
  if a = .anusvara then
    (nasals e.next).map fun n => (a,bare w ++ nasalText n ++ next)
  else [(a,w ++ next)]

def hard : Stop → Bool
  | .k | .t | .p => true
  | _ => false

def change (s : Stop) : Effect := if hard s then .voiceless else .unchanged

theorem labial (body rest : String) (s : Stop) :
    surface ⟨body.toList,.m,s⟩ rest =
      [(.anusvara,body ++ "ṃ" ++ (initial s ++ rest)),
       (.anusvara,body ++ nasalText (partner s) ++ (initial s ++ rest))] := by
  have step : NeuterEnd.issue ⟨body.toList,.m,s⟩ = (.anusvara,body ++ "ṃ") :=
    (NeuterEnd.boundary_iff ..).mpr (.inl ⟨rfl,rfl,rfl⟩)
  have drop : bare (body ++ "ṃ") = body := by
    simp [bare,String.data_append,show "ṃ".data = ['ṃ'] from rfl]
  simp only [surface,step,if_true,nasal_table,List.map_cons,List.map_nil,drop]
  rfl

theorem dental (body rest : String) (s : Stop) :
    surface ⟨body.toList,.d,s⟩ rest =
      [(change s,body ++ (if hard s then "t" else "d") ++ (initial s ++ rest))] := by
  have step : NeuterEnd.issue ⟨body.toList,.d,s⟩ =
      (change s,body ++ (if hard s then "t" else "d")) := by
    rw [NeuterEnd.boundary_iff]
    cases s <;> simp [NeuterEnd.Boundary,NeuterEnd.Unvoiced,NeuterEnd.letters,hard,change]
  have ne : change s ≠ .anusvara := by cases s <;> decide
  simp only [surface,step,if_neg ne]

def follow (x : Input) (t : LimitJoin.Trace) (a : String) : List (Effect × String) :=
  (prepare (LimitJoin.last t.2).stem a x.next).toList.flatMap (surface · x.rest)

abbrev History := B017.Boundary × LimitJoin.Trace × String × Effect

def run (x : Input) : List (History × String) :=
  if gate x then
    (LimitJoin.run (request x (reading x))).flatMap fun (t,a) =>
      (follow x t a).map fun (e,w) => ((reading x,t,a,e),w)
  else []

def joined (x : Input) (b : B017.Boundary) : History :=
  (b,(.abl,LimitJoin.joined (request x b) .abl),"am",.anusvara)

def separate (x : Input) (b : B017.Boundary) : History :=
  (b,(.abl,LimitJoin.free (request x b) .abl),"āt",change x.next)

def together (x : Input) (z : String) :=
  "ā" ++ x.stem ++ z ++ (initial x.next ++ x.rest)

def apart (x : Input) :=
  "ā " ++ bare x.stem ++ "ā" ++ (if hard x.next then "t" else "d") ++
    (initial x.next ++ x.rest)

def Evidence (x : Input) (t : History) (w : String) :=
  ∃ b, Support x b ∧
    ((t = joined x b ∧ (w = together x "ṃ" ∨ w = together x (nasalText (partner x.next)))) ∨
     (t = separate x b ∧ w = apart x))

-- connects: Panini.Whole.LimitJoin | Panini.Whole.NeuterEnd | evaluated | Feed actual active endings through contraction and final voicing to the shared contact layer, then discharge the optional nasal correspondence.
theorem evaluated (x : Input) (b : B017.Boundary) (h : Support x b) :
    run x = [(joined x b,together x "ṃ"),
      (joined x b,together x (nasalText (partner x.next))),(separate x b,apart x)] := by
  obtain ⟨g,d,rfl⟩ := (support_iff x b).mp h
  rw [run,if_pos g,LimitJoin.both _ d]
  have m := (prepared x.stem x.next).1
  have t := (prepared x.stem x.next).2
  simp only [List.flatMap_cons,List.flatMap_nil,follow,LimitJoin.last,LimitJoin.joined,
    LimitJoin.free,LimitJoin.second,request,LimitJoin.freeEnding,m,t,Option.toList_some,labial,dental]
  rfl

theorem reject (x : Input) (h : ¬Domain x) : run x = [] := by
  unfold run
  split
  · rename_i g
    have nd : ¬LimitJoin.Domain (request x (reading x)) :=
      fun d => h ⟨_,(support_iff ..).mpr ⟨g,d,rfl⟩⟩
    rw [LimitJoin.reject _ nd,List.flatMap_nil]
  · rfl

theorem sound_complete (x : Input) (t : History) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  by_cases d : Domain x
  · obtain ⟨b,h⟩ := d
    have unique (k : B017.Boundary) : Support x k ↔ k = b := by
      rw [support_iff]
      obtain ⟨g,p,r⟩ := (support_iff ..).mp h
      rw [and_iff_right g,and_iff_right p,r,eq_comm]
    rw [evaluated x b h]
    simp only [Evidence,unique,exists_eq_left]
    simp [or_assoc,and_or_left]
  · rw [reject x d]
    exact iff_of_false (by simp) (fun ⟨b,h,_⟩ => d ⟨b,h⟩)

theorem progress (x : Input) : Domain x ↔ ∃ t w, Evidence x t w :=
  ⟨fun ⟨b,h⟩ => ⟨_,_,b,h,.inl ⟨rfl,.inl rfl⟩⟩, fun ⟨_,_,b,h,_⟩ => ⟨b,h⟩⟩

def grammar : Pass Input History String := ⟨Domain,Evidence,run,sound_complete,progress⟩

-- connects: Panini.Whole.LimitJoin | Panini.Whole.NeuterEnd | continues | Each licensed history of the semantic request survives to a pronounced edge, and each edge recovers that same history and ending.
theorem continues (x : Input) (b : B017.Boundary) (h : Support x b)
    (t : LimitJoin.Trace) (a : String) :
    (t,a) ∈ LimitJoin.run (request x b) ↔ ∃ e w, ((b,t,a,e),w) ∈ run x := by
  obtain ⟨_,d,rfl⟩ := (support_iff ..).mp h
  rcases t with ⟨c,r⟩
  rw [LimitJoin.complete,evaluated x _ h]
  simp only [LimitJoin.Evidence,d,true_and]
  simp [request,LimitJoin.freeEnding,joined,separate,and_or_left,and_assoc,or_assoc,
    exists_or,exists_and_left]

/-- All scans are over finite input lists or the given natural rank.
There are two formation choices, one preparation and one boundary test
per survivor, with two optional spellings on exactly one branch. -/
theorem size (x : Input) : (run x).length = 3 ↔ Domain x := by
  by_cases d : Domain x
  · obtain ⟨b,h⟩ := d
    exact iff_of_true (by rw [evaluated x b h]; rfl) ⟨b,h⟩
  · simp [reject x d,d]

theorem bound (x : Input) : (run x).length ≤ 3 := by
  by_cases d : Domain x
  · exact Nat.le_of_eq ((size x).mpr d)
  · simp [reject x d]

private def city : Input :=
  ⟨.ang,7,9,[(9,7)],"pāṭaliputra",3,[(9,0),(9,1),(2,3),(9,2)],.g,"acchati"⟩

/-- Constructed sound tests. No claim to analyse or attest the verb.
The other token's report at rank three cannot make this limit inclusive. -/
theorem witnesses :
    reading city = .exclusive ∧
    grammar.outputs city =
      ["āpāṭaliputraṃgacchati","āpāṭaliputraṅgacchati","ā pāṭaliputrādgacchati"] ∧
    (let y := {city with reports := (9,3) :: city.reports,next := .p,rest := "atati"}
     reading y = .inclusive ∧ grammar.outputs y =
      ["āpāṭaliputraṃpatati","āpāṭaliputrampatati","ā pāṭaliputrātpatati"]) := by
  decide +kernel

theorem controls :
    grammar.outputs {city with reports := [(9,0),(2,1),(9,2)]} = [] ∧
    grammar.outputs {city with reports := (9,4) :: city.reports} = [] ∧
    grammar.outputs {city with links := [(7,2)]} = [] ∧
    grammar.outputs {city with particle := .pari} = [] ∧
    grammar.outputs {city with stem := "giri"} = [] ∧
    "ā pāṭaliputrātgacchati" ∉ grammar.outputs city ∧
    "āpāṭaliputramgacchati" ∉ grammar.outputs city := by
  decide +kernel

end Panini.Whole.BoundRole
