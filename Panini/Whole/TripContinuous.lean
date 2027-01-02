import Panini.Whole.TripReplay

/-!
# The two exposed junctions of a Trip clause

Keep the morphology, event checks, and continuous Bhuj tail of TripClause.
At the new contacts ī + pra and a/ā + the actual continuation, no yaṇ,
guṇa, vṛddhi or savarṇadīrgha edit is licensed. The consonants matter.
Under the reading of 8.4.47 in Certified.Consonants, the p of pra and
the v of vrajati may double before r. The bh and p of the intervening
acts stand before vowels. Śākalya keeps singletons. The ācāryas'
long-vowel restriction distinguishes prakṛtya from prakṛtvā.

Only these two new external contacts are treated. All internal spellings
and later joins retain the choices of TripClause, including its nasal
options. This does not exhaust recitational variants or infer a school,
event assignment or register from the text. The examples are formal
controls for this vocabulary.
-/

namespace Panini.Whole.TripContinuous
open Batch.B200 (Doubling)
open Certified
open Gomati (Item)
open Lyap (Suffix)
open Trip (Request)

inductive Final where
  | ii | a | aa
  deriving DecidableEq

def Final.letter : Final → Sandhi.Letter
  | .ii => Sandhi.ii
  | .a => Sandhi.basic .a
  | .aa => Sandhi.aa

def Final.char : Final → Char
  | .ii => 'ī'
  | .a => 'a'
  | .aa => 'ā'

def ending : Suffix → Final
  | .lyap => .a
  | .ktva => .aa

/-- The first consonant with its following sounds up to the first vowel.
In particular, the two characters bh encode one consonant. -/
inductive Head where
  | pra | vra | bhu | bho | pii | paa
  deriving DecidableEq

def Head.text : Head → String
  | .pra => "pra"
  | .vra => "vra"
  | .bhu => "bhu"
  | .bho => "bho"
  | .pii => "pī"
  | .paa => "pā"

def Head.sound : Head → Sound
  | .pra | .pii | .paa => .p
  | .vra => .v
  | .bhu | .bho => .bh

def Head.right : Head → Consonants.Flank
  | .pra | .vra => [some .r,some .a]
  | .bhu => [some .u]
  | .bho => [some .o]
  | .pii => [some .i]
  | .paa => [some .a]

def inspect (s : String) : Option Head :=
  match s.data with
  | 'p' :: 'r' :: 'a' :: _ => some .pra
  | 'v' :: 'r' :: 'a' :: _ => some .vra
  | 'b' :: 'h' :: 'u' :: _ => some .bhu
  | 'b' :: 'h' :: 'o' :: _ => some .bho
  | 'p' :: 'ī' :: _ => some .pii
  | 'p' :: 'ā' :: _ => some .paa
  | _ => none

theorem inspect_head (h : Head) (s : String) :
    inspect (h.text ++ s) = some h := by cases h <;> rfl

def Starts (w : String) (h : Head) := ∃ s, w = h.text ++ s

theorem first (i : Item) (k : Suffix) :
    i.expected.data.getLast? = some Final.ii.char ∧ Starts (Trip.tag k) .pra ∧
    (Trip.tag k).data.getLast? = some (ending k).char := by
  refine ⟨by cases i <;> rfl,?_,by cases k <;> rfl⟩
  cases k
  · exact ⟨"kṛtvā",rfl⟩
  · exact ⟨"kṛtya",rfl⟩

private theorem initial_act (a : Bhuj.Act) (g : Bool) (e : Bhuj.Next)
    (c : Bhuj.Choice) (s : String) :
    ∃ h, h ≠ Head.pra ∧ Starts
      (String.join (Bhuj.say g e (Bhuj.text a (Bhuj.suffix c)) c) ++ s) h := by
  cases c with
  | gerund =>
    cases a with
    | eat =>
      refine ⟨.bhu, by decide, "ktvā" ++ (if g then "bhuktvā" else "") ++ s, ?_⟩
      cases g <;> rfl
    | drink =>
      refine ⟨.pii, by decide, "tvā" ++ (if g then "pītvā" else "") ++ s, ?_⟩
      cases g <;> rfl
  | nasal l r =>
    cases a with
    | eat =>
      refine ⟨.bho, by decide, "ja" ++ Bhuj.printer .food l ++
        Bhuj.finish "bhojam" e r ++ s, ?_⟩
      cases l <;> rfl
    | drink =>
      refine ⟨.paa, by decide, "ya" ++ Bhuj.printer .water l ++
        Bhuj.finish "pāyam" e r ++ s, ?_⟩
      cases l <;> rfl

theorem continuation {x : Request} {cs : List Bhuj.Choice} {w : String}
    (h : Bhuj.Derives x.lead.last x.blocks cs w) :
    ∃ f, f ≠ Head.pra ∧ Starts w f := by
  obtain ⟨a,rfl⟩ := (Bhuj.normal ..).mp h
  cases e : x.blocks with
  | nil => exact ⟨.vra, by decide,"jati",rfl⟩
  | cons b bs =>
    rw [e] at a
    cases cs with
    | nil => contradiction
    | cons c cs =>
      exact initial_act b.head.act (Bhuj.frequent b) (Bhuj.next bs) c (Bhuj.render bs cs)

def Stable (v : Final) (h : Head) :=
  ∀ z, let q : Sandhi.Window := ⟨v.letter,Sandhi.basic h.sound,true,z⟩
       ¬Sandhi.BeforeVowel Sandhi.yanRows q ∧ ¬Sandhi.Guna q ∧
       ¬Sandhi.Elevated q ∧ ¬Sandhi.Homogeneous q

theorem stable (v : Final) (h : Head) : Stable v h := by
  intro z
  dsimp only
  rw [← Sandhi.exactGlide.iff_spec,← Sandhi.exactGuna.iff_spec,
    ← Sandhi.exactVrddhi.iff_spec,← Sandhi.exactHomogeneous.iff_spec]
  cases v <;> cases h <;>
    exact ⟨Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true⟩

def site (d : Doubling) (v : Final) (h : Head) (b : Bool) : Consonants.CopySite :=
  {left := [v.letter.base], sound := h.sound, right := h.right, teacher := d,
   quantity := if Sandhi.long v.letter then .long else .short,
   replacement := if b then [(h.sound,false),(h.sound,false)] else [(h.sound,false)]}

def Contact (d : Doubling) (v : Final) (h : Head) (b : Bool) :=
  let q := site d v h b
  Stable v h ∧ (Consonants.Double Consonants.Direct q ∨
    Consonants.Single .all q ∨ Consonants.Single .long q ∨
    (¬Consonants.Direct q ∧ b = false))

def test (d : Doubling) (v : Final) (h : Head) (b : Bool) :=
  let q := site d v h b
  Consonants.offer Consonants.directSite q || Consonants.keepOne .all q ||
    Consonants.keepOne .long q || (!Consonants.directSite q && !b)

private theorem direct (d : Doubling) (v : Final) (h : Head) (b : Bool) :
    Consonants.directSite (site d v h b) = true ↔ Consonants.Direct (site d v h b) := by
  cases v <;> cases h <;> simp [Consonants.Direct,site,Final.letter,Head.right,
    Consonants.Copyable,Head.sound,Sandhi.basic,Sandhi.ii,Sandhi.aa,Sandhi.Letter.base,
    Batch.B126.Phone.radical] <;> rfl

theorem test_iff (d : Doubling) (v : Final) (h : Head) (b : Bool) :
    test d v h b = true ↔ Contact d v h b := by
  simp only [test,Contact,stable,true_and,Bool.or_eq_true,Bool.and_eq_true,
    Consonants.exactBeforeNonvowel.iff_spec,Consonants.exactSakalya.iff_spec,
    Consonants.exactLong.iff_spec,Bool.not_eq_true',← Bool.not_eq_true,direct,or_assoc]

theorem single (d : Doubling) (v : Final) (h : Head) : Contact d v h false := by
  rw [← test_iff]
  cases d <;> cases v <;> cases h <;> rfl

theorem double (d : Doubling) (v : Final) (h : Head) :
    Contact d v h true ↔ (h = .pra ∨ h = .vra) ∧ d ≠ .sakalya ∧
      (d ≠ .teachers ∨ v = .a) := by
  rw [← test_iff]
  cases d <;> cases v <;> cases h <;> decide

abbrev Copies := Bool × Bool
abbrev Trace := Trip.Trace × Copies

def Junctions (d : Doubling) (i : Item) (k : Suffix) (m : Copies) (s : String) :=
  i.expected.data.getLast? = some Final.ii.char ∧ Starts (Trip.tag k) .pra ∧
  (Trip.tag k).data.getLast? = some (ending k).char ∧ Contact d .ii .pra m.1 ∧
  ∃ h, h ≠ Head.pra ∧ Starts s h ∧ Contact d (ending k) h m.2

def check (d : Doubling) (k : Suffix) (m : Copies) (s : String) :=
  test d .ii .pra m.1 && (inspect s).any fun h => test d (ending k) h m.2

theorem junctions {x : Request} {cs : List Bhuj.Choice} {s : String}
    (g : Bhuj.Derives x.lead.last x.blocks cs s) (d : Doubling) (i : Item)
    (k : Suffix) (m : Copies) :
    check d k m s = true ↔ Junctions d i k m s := by
  obtain ⟨a,b,c⟩ := first i k
  simp only [check,Bool.and_eq_true,test_iff,Junctions,a,b,c,true_and]
  apply and_congr_right
  intro _
  constructor
  · obtain ⟨h,f,t,rfl⟩ := continuation (x := x) g
    rw [inspect_head,Option.any_some,test_iff]
    exact fun u => ⟨h,f,⟨t,rfl⟩,u⟩
  · rintro ⟨h,_,⟨_,rfl⟩,u⟩
    rw [inspect_head,Option.any_some,test_iff]
    exact u

def attach (b : Bool) (extra s : String) := if b then extra ++ s else s

def spell (n : String) (k : Suffix) (m : Copies) (s : String) :=
  n ++ (attach m.1 "p" (Trip.tag k) ++ attach m.2 "v" s)

def Derives (d : Doubling) (x : Request) (t : Trace) (w : String) :=
  Carrier.Eligible x.lead ∧ Carrier.Allowed x.lead t.1.1 ∧
    ∃ s, Bhuj.Derives x.lead.last x.blocks t.1.2 s ∧
      Junctions d x.lead.owner.item t.1.1 t.2 s ∧
      w = spell x.lead.owner.item.expected t.1.1 t.2 s

def modes : List Copies := [(false,false),(false,true),(true,false),(true,true)]

theorem member (m : Copies) : m ∈ modes := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> decide

def run (d : Doubling) (x : Request) : List (Trace × String) :=
  (Carrier.run x.lead).flatMap fun a =>
    (Bhuj.run (Trip.onward x)).flatMap fun b =>
      ((modes.filter fun m => check d a.1.1 m b.2)).map fun m =>
        (((a.1.1,b.1),m),spell a.1.2.1 a.1.1 m b.2)

-- connects: Panini.Whole.CarrierClause | Panini.Certified.Consonants | run_iff | The subject and the actual continuation supply two new vowel and consonant contacts for the same chain of actions.
theorem run_iff (d : Doubling) (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run d x ↔ Derives d x t w := by
  rcases t with ⟨⟨k,cs⟩,p,v⟩
  simp only [run,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.exists,
    Carrier.exact,Carrier.Derives,Bhuj.exact,Trip.onward,Prod.mk.injEq,member,true_and]
  constructor
  · rintro ⟨_,_,_,_,⟨e,a,rfl,rfl,rfl⟩,_,s,g,_,_,j,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩
    exact ⟨e,a,s,g,(junctions (x := x) g ..).mp j,rfl⟩
  · rintro ⟨e,a,s,g,j,rfl⟩
    exact ⟨k,_,_,_,⟨e,a,rfl,rfl,rfl⟩,cs,s,g,p,v,(junctions (x := x) g ..).mpr j,
      ⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩

def grammar (d : Doubling) : Pass Request Trace String where
  accepts := Trip.Eligible
  allows := Derives d
  run := run d
  checked := run_iff d
  progress x := by
    constructor
    · rintro ⟨e,a⟩
      obtain ⟨cs,s,g⟩ := (Bhuj.grammar.progress (Trip.onward x)).mp a
      obtain ⟨h,f,b⟩ := continuation (x := x) g
      obtain ⟨u,r,t⟩ := first x.lead.owner.item .lyap
      exact ⟨((.lyap,cs),false,false),_,e,.inl rfl,s,g,
        ⟨u,r,t,single ..,h,f,b,single ..⟩,rfl⟩
    · rintro ⟨_,_,e,_,_,g,_,_⟩
      exact ⟨e,(Bhuj.grammar.progress (Trip.onward x)).mpr ⟨_,_,g⟩⟩

/-! ## Reading without enumerating the action choices

The candidate split uses the first letter of the subject, pp, the
distinction between ty and tv, and vv. The subsequent equality check is
essential since the split by itself need not reject malformed strings. -/

def splitLead (w : String) : Item × Suffix × Bool × String :=
  let i : Item := match w.data.head? with
    | some 'y' => .barley
    | some 'v' => .tree
    | _ => .cow
  let a := w.data.drop i.expected.data.length
  let p := a.take 2 == ['p','p']
  let b := if p then a.drop 1 else a
  let k : Suffix := if (b.drop 6).head? == some 'v' then .ktva else .lyap
  (i,k,p,String.mk (b.drop (Trip.tag k).data.length))

theorem lead_inverse (i : Item) (k : Suffix) (p : Bool) (s : String) :
    splitLead (i.expected ++ (attach p "p" (Trip.tag k) ++ s)) = (i,k,p,s) := by
  cases i <;> cases k <;> cases p <;> rfl

def splitTail (s : String) : Bool × String :=
  if s.data.take 2 == ['v','v'] then (true,String.mk (s.data.drop 1)) else (false,s)

theorem tail_inverse {d : Doubling} {i : Item} {k : Suffix} {m : Copies} {s : String}
    (j : Junctions d i k m s) : splitTail (attach m.2 "v" s) = (m.2,s) := by
  rcases m with ⟨p,v⟩
  obtain ⟨_,_,_,_,h,f,⟨t,rfl⟩,c⟩ := j
  cases v with
  | false => cases h <;> rfl
  | true =>
    obtain rfl := ((double ..).mp c).1.resolve_left f
    rfl

abbrev Parts := Item × Suffix × Copies × String

def splitText (w : String) : Parts :=
  let (i,k,p,s) := splitLead w
  let (v,t) := splitTail s
  (i,k,(p,v),t)

theorem parts {d : Doubling} {i : Item} {k : Suffix} {m : Copies} {s : String}
    (j : Junctions d i k m s) :
    splitText (spell i.expected k m s) = (i,k,m,s) := by
  simp only [splitText,spell,lead_inverse,tail_inverse j]

def readAs (d : Doubling) (x : Request) (w : String) (z : Parts) : Option Trace :=
  let (i,k,m,s) := z
  if w == spell i.expected k m s && check d k m s &&
      (Carrier.run x.lead).any (fun a => a.1.1 == k && x.lead.owner.item == i)
  then (fun cs => ((k,cs),m)) <$> Bhuj.read (Trip.onward x) s
  else none

def read (d : Doubling) (x : Request) (w : String) :=
  readAs d x w (splitText w)

private theorem read_as (d : Doubling) (x : Request) (w : String) (i : Item)
    (k : Suffix) (m : Copies) (s : String) (t : Trace) :
    readAs d x w (i,k,m,s) = some t ↔
    ((w = spell i.expected k m s ∧ check d k m s = true) ∧
     Carrier.Eligible x.lead ∧ Carrier.Allowed x.lead k ∧ x.lead.owner.item = i) ∧
    ∃ cs, Bhuj.Derives x.lead.last x.blocks cs s ∧ ((k,cs),m) = t := by
  simp only [readAs,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
    Trip.checks]
  rw [Option.map_eq_some]
  simp only [Bhuj.reader,Bhuj.exact,Trip.onward]

-- connects: Panini.Whole.TripReader | Panini.Whole.BhujRead | reader | Restore the two word junctions, then read each arbitrarily long continuation under the original agent and clock.
theorem reader (d : Doubling) (x : Request) (w : String) (t : Trace) :
    read d x w = some t ↔ (t,w) ∈ run d x := by
  rw [run_iff,read]
  constructor
  · obtain ⟨i,k,m,s⟩ := splitText w
    rw [read_as]
    rintro ⟨⟨⟨rfl,c⟩,e,a,rfl⟩,cs,g,rfl⟩
    exact ⟨e,a,s,g,(junctions (x := x) g ..).mp c,rfl⟩
  · rcases t with ⟨⟨k,cs⟩,m⟩
    rintro ⟨e,a,s,g,j,rfl⟩
    rw [parts j,read_as]
    exact ⟨⟨⟨rfl,(junctions (x := x) g ..).mpr j⟩,e,a,rfl⟩,cs,g,rfl⟩

theorem unique {d : Doubling} {x : Request} {w : String} {t u : Trace}
    (a : (t,w) ∈ run d x) (b : (u,w) ∈ run d x) : t = u :=
  Option.some.inj (((reader ..).mpr a).symm.trans ((reader ..).mpr b))

/-! ## Unknown action lists

Undo the two joins and let the original inverse count eating and drinking
episodes. A repeated expression can represent more than two episodes.
The recovered request need not be the original one. -/

def restore (d : Doubling) (w : String) : Option String :=
  let (i,k,m,s) := splitText w
  if w == spell i.expected k m s && check d k m s
  then some (Trip.initial (i,k) ++ s) else none

theorem restored (d : Doubling) (x : Request) (w : String) :
    w ∈ (grammar d).outputs x ↔
      ∃ u, restore d w = some u ∧ u ∈ Trip.grammar.outputs x := by
  rw [Pass.realizes]
  change (∃ t, Derives d x t w) ↔ _
  constructor
  · rintro ⟨⟨⟨k,cs⟩,m⟩,e,a,s,g,j,rfl⟩
    refine ⟨Trip.initial (x.lead.owner.item,k) ++ s,?_,(Trip.surface ..).mpr
      ⟨e,k,s,a,(Bhuj.outputs ..).mpr ⟨cs,g⟩,rfl⟩⟩
    have b := (junctions (x := x) g d _ _ _).mpr j
    simp only [restore,parts j,beq_self_eq_true,b,Bool.and_self,if_true]
  · rintro ⟨u,p,h⟩
    obtain ⟨e,k,s,a,t,h'⟩ := (Trip.surface ..).mp h
    obtain ⟨cs,g⟩ := (Bhuj.outputs ..).mp t
    unfold restore at p
    generalize splitText w = z at p
    rcases z with ⟨i,l,m,r⟩
    simp only [Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
      Option.some.injEq] at p
    obtain ⟨⟨f,b⟩,p⟩ := p
    have j : Trip.initial (i,l) ++ r = Trip.initial (x.lead.owner.item,k) ++ s :=
      p.trans h'
    obtain ⟨z,rfl⟩ := Trip.disjoint j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact ⟨((l,cs),m),e,a,r,g,(junctions (x := x) g ..).mp b,f⟩

def Witness (d : Doubling) (w : String) (v : Bool) (n : Nat) (x : Request) :=
  x.lead.vedic = v ∧ w ∈ (grammar d).outputs x ∧ (Group.heard x.blocks).length = n

theorem witness_iff (d : Doubling) (w : String) (v : Bool) (n : Nat) (x : Request) :
    Witness d w v n x ↔ ∃ u, restore d w = some u ∧ Trip.Witness u v n x := by
  rw [Witness,restored]
  exact ⟨fun ⟨a,⟨u,h,t⟩,b⟩ => ⟨u,h,a,t,b⟩,fun ⟨u,h,a,t,b⟩ => ⟨a,⟨u,h,t⟩,b⟩⟩

def range (d : Doubling) (w : String) (v : Bool) : Loose.Range :=
  match restore d w with
  | none => .empty
  | some u => Trip.range u v

-- connects: Panini.Whole.TripReplay | Panini.Certified.Consonants | counts | Checked reversal of permissible doubling preserves exactly the possible event counts for a register.
theorem counts (d : Doubling) (w : String) (v : Bool) (n : Nat) :
    (range d w v).contains n = true ↔ ∃ x, Witness d w v n x := by
  cases e : restore d w with
  | none => simp [range,e,witness_iff,Loose.Range.contains]
  | some u => simp [range,e,witness_iff,Trip.counts]

def replay (d : Doubling) (w : String) (v : Bool) (n : Nat) :=
  (restore d w).bind fun u => Trip.replay u v n

theorem sound {d : Doubling} {w : String} {v : Bool} {n : Nat} {x : Request}
    (e : replay d w v n = some x) : Witness d w v n x := by
  obtain ⟨u,h,g⟩ := Option.bind_eq_some.mp e
  exact (witness_iff ..).mpr ⟨u,h,Trip.sound _ _ _ _ g⟩

theorem complete (d : Doubling) (w : String) (v : Bool) (n : Nat) :
    (replay d w v n).isSome = true ↔ ∃ x, Witness d w v n x := by
  cases e : restore d w <;> simp [replay,e,witness_iff,Trip.complete]

/-- With no intervening act, both new contacts can be doubling sites.
After ī and ā the ācāryas allow only a singleton. -/
theorem schools :
    (grammar .unrestricted).outputs ⟨Carrier.regular,[]⟩ =
      ["gomatīprakṛtyavrajati","gomatīprakṛtyavvrajati",
       "gomatīpprakṛtyavrajati","gomatīpprakṛtyavvrajati"] ∧
    (grammar .teachers).outputs ⟨Carrier.sample .tree true,[]⟩ =
      ["vṛkṣavatīprakṛtvāvrajati","vṛkṣavatīprakṛtyavrajati","vṛkṣavatīprakṛtyavvrajati"] ∧
    (grammar .sakalya).outputs ⟨Carrier.regular,[]⟩ = ["gomatīprakṛtyavrajati"] := by
  decide +kernel

theorem controls :
    read .sakatayana ⟨Trip.subject .cow false 2,[Bhuj.prior .eat 0 true]⟩
      "gomatīpprakṛtyabhojaṃbhojav̐vrajati" = some ((.lyap,[.nasal false true]),true,false) ∧
    read .unrestricted ⟨Carrier.regular,[]⟩ "gomatīpprakṛtyavvrajati" =
      some ((.lyap,[]),true,true) ∧
    read .sakalya ⟨Carrier.regular,[]⟩ "gomatīpprakṛtyavrajati" = none ∧
    read .unrestricted ⟨Carrier.regular,[]⟩ "gomatī prakṛtya vrajati" = none ∧
    read .unrestricted ⟨Carrier.regular,[]⟩ "gomatyprakṛtyavrajati" = none ∧
    read .unrestricted ⟨Carrier.regular,[]⟩ "gomatīprakṛtvāvrajati" = none ∧
    read .unrestricted ⟨Trip.subject .barley false 2,[Bhuj.prior .drink 0 false]⟩
      "yavamatīprakṛtyappītvāvrajati" = none ∧
    run .unrestricted ⟨{Carrier.regular with motionId := 2},[]⟩ = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem count_controls :
    range .teachers "gomatīprakṛtvāvvrajati" true = .empty ∧
    range .teachers "gomatīprakṛtyavvrajati" false = .single 0 ∧
    range .unrestricted "yavamatīpprakṛtvābhuktvāpītvāvrajati" true = .single 2 ∧
    range .unrestricted "gomatīpprakṛtyabhojaṃbhojav̐vrajati" false = .fromN 2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.TripContinuous
