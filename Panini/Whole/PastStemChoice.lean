import Panini.Certified.PastStems
import Panini.Certified.VedicGerundives
import Panini.Certified.VedicAlternation

/-!
# Resolving the vikaraṇa slot before testing a Vedic alternative

Take the root, spelling, upadeśa, class, sense, register, role and ending
as analysed in Certified.PastStems. An empty slot before luṅ first gets
cli. Following B034.choices, try kṣa over sic, then caṅ, aṅ and ciṇ.
The positive restriction on embracing śliṣ takes precedence over the
puṣādi grant. Each optional withdrawal retains *all* the earlier live
alternatives. For ciṇ we include B035's object and action readings,
including karmakartṛ. The latter status is given after comparison.
No separate 3.1.89-only veto, independent vārttika or further root
exception is assumed to apply. The special option on duh is explicit.
These are choices of marked signs, before augments, later loss, copying
and inflection. Inputs must describe a coherent lexical and grammatical
analysis. The computation does not settle the possibility of combining
arbitrary annotations in Sanskrit.

Compare Whole.AoristStem on lip, Whole.WitnessKsa on śliṣ,
Whole.ActObject on a vowel-final self-reading, B034 on śvi and B035
on duh and rudh. The general competition below also works before
other persons and numbers. Sources are the Kāśikā, Nyāsa and
Prathamā-vṛtti readings detailed at the corresponding local certificates.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/meta/articles/prathamA-vRttiH/3/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.60.htm
-/

namespace Panini.Whole.PastStemChoice
open Certified PastStems

private theorem proposed (x : Input) (m : PastStems.Marker) : Gives (trial x m) m :=
  (shape_iff ..).mp rfl
private theorem refused (x : Input) (m : PastStems.Marker) : Veto (denial x m) m :=
  (shape_iff ..).mp rfl
private theorem accepting (x : Input) (m : PastStems.Marker) : Allows (trial x m) m :=
  .inl (proposed x m)
private theorem declining (x : Input) (m : PastStems.Marker) : Allows (denial x m) m :=
  .inr (refused x m)

def Open (x : Input) := Lung x ∧ x.current = none

def installed (x : Input) : Input := {x with current := some (trial x .cli).out.slot}

theorem insert_iff (x : Input) : run cli (trial x .cli) ↔ Open x := by
  rw [exactCli.iff_spec,Cli,and_iff_left (proposed ..)]
  rfl

def replace (m : PastStems.Marker) (allow decline : Bool) (old : List PastStems.Marker) :=
  if allow then m :: (if decline then old else []) else old

/-- A derivation either uses the new sign or has an earlier source
which survives every obligatory prescription. -/
def Step (m : PastStems.Marker) (grant withdraw : Prop) (old : PastStems.Marker → Prop) (z : PastStems.Marker) :=
  (z = m ∧ grant) ∨ (old z ∧ (grant → withdraw))

private theorem step_iff {m z : PastStems.Marker} {g d : Bool} {G D : Prop}
    {xs : List PastStems.Marker} {Earlier : PastStems.Marker → Prop}
    (hg : g ↔ G) (hd : d ↔ D) (h : z ∈ xs ↔ Earlier z) :
    z ∈ replace m g d xs ↔ Step m G D Earlier z := by
  rw [Step,← hg,← hd,← h]
  cases g <;> cases d <;> simp [replace,and_comm]

private theorem nb (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

/-! Each stage below inspects the same installed cli. A blocked
substitution never performs a deletion or occupies the slot. -/

def KsaLive (x : Input) :=
  x.withIt = false ∧ KsaEnd x.form ∧ x.root ≠ .lex "dṛś.see" ∧
    (x.root = .lex "śliṣ.join" → .embracing ∈ x.senses)

def First (x : Input) (z : PastStems.Marker) :=
  (z = .ksa ∧ KsaLive x) ∨ (z = .sic ∧ ¬ KsaLive x)

def first (x : Input) :=
  let y := installed x
  if run ksa (trial y .ksa) && !run drs (denial y .ksa) && !run slis (denial y .ksa)
  then [PastStems.Marker.ksa] else if run sic (trial y .sic) then [.sic] else []

private theorem notGiven (x : Input) (m : PastStems.Marker) : ¬ Gives (denial x m) m := by
  simp [Gives,StringAt,denial,execute,shape]

private theorem notVeto (x : Input) (m : PastStems.Marker) : ¬ Veto (trial x m) m := by
  simp [Veto,StringAt,trial,execute,shape]

private theorem replacing_here {x : Input} (h : Open x) : Replacing (installed x) :=
  ⟨h.1,rfl⟩

private theorem ksa_here {x : Input} (h : Open x) :
    KsaContext (installed x) ↔ x.withIt = false ∧ KsaEnd x.form :=
  and_iff_right (replacing_here h)

theorem first_iff {x : Input} (h : Open x) (z : PastStems.Marker) : z ∈ first x ↔ First x z := by
  let y := installed x
  have k : (run ksa (trial y .ksa) && !run drs (denial y .ksa) &&
      !run slis (denial y .ksa)) = true ↔ KsaLive x := by
    simp only [Bool.and_eq_true,nb,exactKsa.iff_spec,exactDrs.iff_spec,exactSlis.iff_spec,
      Ksa,Drs,Slis,proposed,refused,notGiven,and_true,and_false,false_or]
    change (KsaContext y ∧ ¬ (KsaContext y ∧ x.root = .lex "dṛś.see")) ∧
      ¬ (KsaContext y ∧ x.root = .lex "śliṣ.join" ∧ .embracing ∉ x.senses) ↔ _
    rw [ksa_here h,KsaLive]
    constructor
    · rintro ⟨⟨⟨a,b⟩,n⟩,w⟩
      exact ⟨a,b,fun e => n ⟨⟨a,b⟩,e⟩,
        fun e => Classical.byContradiction fun f => w ⟨⟨a,b⟩,e,f⟩⟩
    · rintro ⟨a,b,n,w⟩
      exact ⟨⟨⟨a,b⟩,fun e => n e.2⟩,fun e => e.2.2 (w e.2.1)⟩
  have s := (exactSic.iff_spec (trial y .sic)).mpr ⟨replacing_here h,proposed ..⟩
  dsimp only [first]
  split
  · rename_i yes
    simp [First,k.mp yes]
  · rename_i no
    have e : ¬ KsaLive x := mt k.mpr no
    simp [First,e,show run sic (trial (installed x) .sic) = true from s]

def CanOptional (x : Input) :=
  Agent x ∧ ((x.root = .lex "dheṭ.drink" ∨ x.root = .lex "śvi.moveGrow") ∨
    (x.vedic = true ∧ x.root = .lex "gupū.protect"))

def CanLive (x : Input) :=
  ((Agent x ∧ (NiStem x.root ∨ x.root = .lex "śri" ∨ x.root = .lex "dru" ∨
      x.root = .lex "sru")) ∨ CanOptional x) ∧
    ¬ (Agent x ∧ x.vedic = true ∧ CanException x.root)

def WithCan (x : Input) := Step .can (CanLive x) (CanOptional x) (First x)

def canOption (q : Query) := run drinkGrow q || run gup q

def second (x : Input) :=
  let y := installed x
  replace .can ((run can (trial y .can) || canOption (trial y .can)) &&
    !run noCan (denial y .can)) (canOption (denial y .can)) (first x)

private theorem active_here {x : Input} (h : Open x) :
    AgentCli (installed x) ↔ Agent x := and_iff_right (replacing_here h)

private theorem can_iff {x : Input} (h : Open x) (w : Word)
    (a : Allows ⟨installed x,w⟩ .can) :
    canOption ⟨installed x,w⟩ ↔ CanOptional x := by
  simp only [canOption,Bool.or_eq_true,exactDrinkGrow.iff_spec,exactGup.iff_spec,
    DrinkGrow,Gup,a,and_true,active_here h,← and_or_left]
  rfl

theorem second_iff {x : Input} (h : Open x) (z : PastStems.Marker) : z ∈ second x ↔ WithCan x z := by
  apply step_iff _ (can_iff h _ (declining ..)) (first_iff h z)
  have b : canOption (trial (installed x) .can) ↔ CanOptional x := can_iff h _ (accepting ..)
  rw [Bool.and_eq_true,nb,Bool.or_eq_true,exactCan.iff_spec,Can,b,
    exactNoCan.iff_spec,NoCan]
  change ((AgentCli (installed x) ∧ _ ∧ Gives (trial (installed x) .can) .can) ∨ _) ∧
    ¬ (AgentCli (installed x) ∧ _ ∧ _ ∧ Veto (denial (installed x) .can) .can) ↔ _
  rw [and_iff_left (proposed ..),and_iff_left (refused ..),active_here h]
  rfl

def ActiveEnding (x : Input) (p : Pada) :=
  Agent x ∧ ∃ r n, x.next = .lung p r n

private theorem pada_here (x : Input) (p : Pada) :
    PadaCli (installed x) p ↔ ActiveEnding x p := and_iff_right rfl

private theorem tx (x : Input) (m : PastStems.Marker) : (trial x m).x = x := rfl
private theorem dx (x : Input) (m : PastStems.Marker) : (denial x m).x = x := rfl

def AgeRoots (r : Base) :=
  r = .lex "jṝ.age" ∨ r = .lex "stambhu.sūtra" ∨ r = .lex "mrucu.move" ∨
  r = .lex "mlucu.move" ∨ r = .lex "grucu.steal" ∨ r = .lex "glucu.steal" ∨
  r = .lex "gluñcu.move" ∨ r = .lex "śvi.moveGrow"

def AnOptional (x : Input) :=
  (ActiveEnding x .middle ∧ LipFamily x) ∨ (ActiveEnding x .para ∧ .ir ∈ x.markers) ∨
  (ActiveEnding x .para ∧ AgeRoots x.root)

def AnLive (x : Input) :=
  (Agent x ∧ (x.root = .lex "asu.throw" ∨ x.root = .lex "vac.speak" ∨
    x.root = .lex "vac.fromBrūñ" ∨ x.root = .lex "khyā.tell" ∨ x.root = .lex "khyā.fromCakṣiṅ")) ∨
  (Agent x ∧ LipFamily x) ∨
  ((ActiveEnding x .para ∧ ((.pusadi ∈ x.groups ∧ x.gana = .div) ∨
    .dyutadi ∈ x.groups ∨ .vocalicL ∈ x.markers)) ∧
    ¬ ((x.withIt = false ∧ KsaEnd x.form) ∧ x.root = .lex "śliṣ.join" ∧ .embracing ∈ x.senses)) ∨
  (Agent x ∧ (x.root = .lex "sṛ.hu.move" ∨ x.root = .lex "śāsu.instruct" ∨
     x.root = .lex "ṛ.hu.move")) ∨
  (Agent x ∧ x.vedic = true ∧ (x.root = .lex "kṛñ" ∨ x.root = .lex "mṛṅ.die" ∨
    x.root = .lex "dṛ.tear" ∨ x.root = .lex "ruh.arise")) ∨ AnOptional x

def WithAn (x : Input) := Step .an (AnLive x) (AnOptional x) (WithCan x)

def anOption (q : Query) := run lipMiddle q || (run ir q || run age q)

def anGrant (y : Input) :=
  let q := trial y .an
  run throwSpeak q || (run lip q || ((run pus q && !run slis (trial y .ksa)) ||
    (run motion q || (run vedicAn q || anOption q))))

def third (x : Input) :=
  replace .an (anGrant (installed x)) (anOption (denial (installed x) .an)) (second x)

private theorem an_iff (x : Input) (w : Word) (a : Allows ⟨installed x,w⟩ .an) :
    anOption ⟨installed x,w⟩ ↔ AnOptional x := by
  simp only [anOption,Bool.or_eq_true,exactLipMiddle.iff_spec,exactIr.iff_spec,exactAge.iff_spec,
    LipMiddle,Ir,Age,a,and_true,pada_here]
  rfl

theorem third_iff {x : Input} (h : Open x) (z : PastStems.Marker) : z ∈ third x ↔ WithAn x z := by
  apply step_iff _ (an_iff x _ (declining ..)) (second_iff h z)
  have o : anOption (trial (installed x) .an) ↔ AnOptional x := an_iff x _ (accepting ..)
  simp only [anGrant,Bool.or_eq_true,Bool.and_eq_true,nb,o,exactThrowSpeak.iff_spec,
    exactLip.iff_spec,exactPus.iff_spec,exactSlis.iff_spec,exactMotion.iff_spec,exactVedicAn.iff_spec,
    ThrowSpeak,Lip,Pus,Slis,Motion,VedicAn,proposed,notVeto,and_true,and_false,or_false,tx,
    active_here h,pada_here,ksa_here h]
  rfl

def BeforeTa (x : Input) := x.next = .lung .middle .third .sg

private theorem ta_here (x : Input) : Ta (installed x) ↔ BeforeTa x := and_iff_right rfl

def CinOptional (x : Input) :=
  (BeforeTa x ∧ Agent x ∧ (x.root = .lex "dīp.shine" ∨ x.root = .lex "jan.arise" ∨
    x.root = .lex "budh.div.know" ∨ x.root = .lex "pūr.fill" ∨ x.root = .lex "tāy.extendProtect" ∨
    x.root = .lex "pyāy.grow")) ∨
  (BeforeTa x ∧ x.meaning = .objectAgent ∧ VowelFinal x.form) ∨
  (BeforeTa x ∧ x.meaning = .objectAgent ∧ x.root = .lex "duh.fill")

def CinLive (x : Input) :=
  ((BeforeTa x ∧ ActionOrObject x) ∨ (BeforeTa x ∧ Agent x ∧ x.root = .lex "pad.move") ∨
   CinOptional x) ∧
  ¬ ((BeforeTa x ∧ x.meaning = .objectAgent ∧ x.root = .lex "rudhir.obstruct") ∨
    (BeforeTa x ∧ x.root = .lex "tap.heat" ∧ (x.meaning = .objectAgent ∨ .regret ∈ x.senses)))

def Winner (x : Input) := Step .cin (CinLive x) (CinOptional x) (WithAn x)

def cinOption (q : Query) := run shine q || (run selfVowel q || run selfDuh q)

def cinGrant (y : Input) :=
  let q := trial y .cin
  let v := denial y .cin
  (run cin q || (run pad q || cinOption q)) && !(run selfRudh v || run tap v)

def fourth (x : Input) :=
  replace .cin (cinGrant (installed x)) (cinOption (denial (installed x) .cin)) (third x)

private theorem cin_iff (x : Input) (w : Word) (a : Allows ⟨installed x,w⟩ .cin) :
    cinOption ⟨installed x,w⟩ ↔ CinOptional x := by
  simp only [cinOption,Bool.or_eq_true,exactShine.iff_spec,exactSelfVowel.iff_spec,
    exactSelfDuh.iff_spec,Shine,SelfVowel,SelfDuh,a,and_true,ta_here]
  rfl

theorem fourth_iff {x : Input} (h : Open x) (z : PastStems.Marker) :
    z ∈ fourth x ↔ Winner x z := by
  apply step_iff _ (cin_iff x _ (declining ..)) (third_iff h z)
  have o : cinOption (trial (installed x) .cin) ↔ CinOptional x := cin_iff x _ (accepting ..)
  simp only [cinGrant,Bool.or_eq_true,Bool.and_eq_true,nb,o,exactCin.iff_spec,
    exactPad.iff_spec,exactSelfRudh.iff_spec,exactTap.iff_spec,Cin,Pad,SelfRudh,Tap,
    proposed,refused,and_true,tx,dx,ta_here]
  rfl

def winners (x : Input) :=
  if run cli (trial x .cli) then fourth x else []

theorem winners_iff (x : Input) (m : PastStems.Marker) :
    m ∈ winners x ↔ Open x ∧ Winner x m := by
  rw [winners,List.mem_ite_nil_right,insert_iff]
  exact and_congr_right fun h => fourth_iff h m

def simple (x : Input) := (winners x).map fun m => execute x (.put m)

def Finite (x : Input) (w : Word) :=
  Open x ∧ Winner x w.slot ∧ Gives ⟨x,w⟩ w.slot

theorem simple_iff (x : Input) (w : Word) : w ∈ simple x ↔ Finite x w := by
  simp only [simple,List.mem_map,winners_iff,Finite,Gives,← shape_iff]
  constructor
  · rintro ⟨m,⟨e,t⟩,rfl⟩
    exact ⟨e,t,rfl⟩
  · rintro ⟨e,t,q⟩
    exact ⟨w.slot,⟨e,t⟩,q.symm⟩

/-! ## When the finite specification moves to kṛñ

Restrict the ām comparison to agent parasmaipada tip and jhi of luṅ.
The direct construction is always available independently. In the
other construction the finite sign belongs to the auxiliary alone.
Its root and spelling replace the main analysis and its preverbs are
empty. Only the finite slot and register carry across. The second
sound string is the inflected auxiliary supplied by 3.1.42 or its
independent citation. Its phonological derivation is outside the
claim. Follow the tip reading of akaḥ and the predication-indexed
evidence test of Certified.VedicGerundives.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.42.htm
-/

open VedicGerundives (Citation Dhatu Parts)

def entry : String → Dhatu
  | "sad" => .sad | "jan.arise" => .jan | "ci" => .ci | "ram" => .ram
  | "vid.know" => .vid | "kṛñ" => .kr | s => .other s

def lexical (x : Input) : VedicGerundives.Verb :=
  match x.root with
  | .lex s => ⟨x.preverbs,entry s,.plain⟩
  | .nic s => ⟨x.preverbs,entry s,.causative⟩
  | .nin s => ⟨x.preverbs,entry s,.other "ṇiṅ"⟩
  | .other s => ⟨x.preverbs,.other s,.other "derived"⟩

def request (x : Input) (cs : List Citation) : VedicGerundives.Input :=
  ⟨x.vedic,lexical x,⟨.aorist,if x.next = .lung .para .third .sg then "tip" else "jhi"⟩,cs⟩

def paired (i : VedicGerundives.Input) :=
  if i.vedic then VedicGerundives.listed i.verb i.slot ++ VedicGerundives.more i else []

def Pair (i : VedicGerundives.Input) (p : Parts) :=
  i.vedic = true ∧ (VedicGerundives.Named i.verb i.slot (p.1 ++ ['ā','m']) p.2 ∨
    VedicGerundives.Evidence i p.1 p.2)

theorem paired_iff (i : VedicGerundives.Input) (p : Parts) : p ∈ paired i ↔ Pair i p := by
  let q : VedicGerundives.Offer :=
    ⟨i,.combine p.1 ['ā','m'] VedicGerundives.kr i.slot p.2⟩
  have eq : p ∈ paired i ↔ VedicGerundives.offer q := by
    rcases p with ⟨b,a⟩
    simp [paired,List.mem_ite_nil_right,VedicGerundives.offer,q,List.any_eq_true,
      show "ām".toList = ['ā','m'] from rfl,eq_comm (a := b),eq_comm (a := a)]
  rw [eq,VedicGerundives.exactPeriphrastic.iff_spec]
  simp [VedicGerundives.OptionalAm,q,VedicGerundives.kr,Pair]

def auxiliary (x : Input) : Input :=
  {root := .lex "kṛñ",form := .vocalized [.c "k"] .rv [],gana := .tan,
   current := none,vedic := x.vedic,next := x.next}

def admitsAm (x : Input) :=
  run cli (trial x .cli) && x.meaning == .agent &&
    [Following.lung .para .third .sg,.lung .para .third .pl].contains x.next

def AmSite (x : Input) :=
  Open x ∧ x.meaning = .agent ∧
    (x.next = .lung .para .third .sg ∨ x.next = .lung .para .third .pl)

theorem admits_iff (x : Input) : admitsAm x ↔ AmSite x := by
  simp [admitsAm,insert_iff,AmSite,and_assoc]

/-- Parts store the base before ām and the independently supplied
auxiliary text. A present pair therefore identifies a different owner
of the finite slot. -/
def aorists (x : Input) (cs : List Citation) : List (Option Parts × Word) :=
  ((simple x).map fun w => (none,w)) ++
    if admitsAm x then
      (paired (request x cs)).flatMap fun b =>
        (simple (auxiliary x)).map fun w => (some b,w)
    else []

def History (x : Input) (cs : List Citation) (p : Option Parts) (w : Word) :=
  (p = none ∧ Finite x w) ∨
  (AmSite x ∧ ∃ b, p = some b ∧ Pair (request x cs) b ∧ Finite (auxiliary x) w)

-- connects: Panini.Certified.VedicGerundives | Panini.Certified.PastStems | aorist_iff | An available periphrasis transfers the same ending to a fresh kṛñ analysis before all competing cli replacements are recomputed.
theorem aorist_iff (x : Input) (cs : List Citation) (p : Option Parts) (w : Word) :
    (p,w) ∈ aorists x cs ↔ History x cs p w := by
  simp only [aorists,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_ite_nil_right,admits_iff,simple_iff,paired_iff,Prod.mk.injEq,History]
  constructor
  · rintro (⟨_,h,rfl,rfl⟩|⟨a,b,t,_,s,rfl,rfl⟩)
    · exact .inl ⟨rfl,h⟩
    · exact .inr ⟨a,b,rfl,t,s⟩
  · rintro (⟨rfl,h⟩|⟨a,b,rfl,t,s⟩)
    · exact .inl ⟨w,h,rfl,rfl⟩
    · exact .inr ⟨a,b,t,w,s,rfl,rfl⟩

theorem transferred {x : Input} {cs : List Citation} {b : Parts} {w : Word}
    (h : (some b,w) ∈ aorists x cs) :
    w.source = .lex "kṛñ" ∧ w.preverbs = [] ∧ w.next = x.next ∧ w.slot = .an := by
  obtain ⟨a,d,e,p,f⟩ := ((aorist_iff ..).mp h).resolve_left (by simp)
  have v : x.vedic = true := p.1
  have only : simple (auxiliary x) = [execute (auxiliary x) (.put .an)] := by
    rcases a.2.2 with t|t <;> simp only [auxiliary,v,t] <;> rfl
  have mem := (simple_iff ..).mpr f
  rw [only,List.mem_singleton] at mem
  subst w
  exact ⟨rfl,rfl,rfl,rfl⟩

private def fresh (x : Input) := {x with current := none}
private def bare (r : String) : Input := {root := .lex r,current := none}

theorem agent_controls :
    winners (fresh seeRoot) = [.an,.sic] ∧
    winners (bare "śvi.moveGrow") = [.an,.can,.sic] ∧
    winners {bare "śvi.moveGrow" with next := .lung .middle .third .du} = [.can,.sic] ∧
    winners {bare "ṛ.hu.move" with gana := .hu, preverbs := ["sam"],
                                    vedic := true,next := .lung .middle .third .pl} = [.an] ∧
    winners (fresh joinRoot) = [.an] ∧
    winners {fresh joinRoot with senses := [.embracing]} = [.ksa] ∧
    winners seeRoot = [] ∧ winners (finiteExample "pac") = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem register_controls :
    winners (bare "gupū.protect") = [.sic] ∧
    winners {bare "gupū.protect" with vedic := true} = [.can,.sic] ∧
    winners {root := .nic "dhvan.sound",current := none} = [.can] ∧
    winners {root := .nic "dhvan.sound",current := none,vedic := true} = [.sic] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem ta_controls :
    winners (fresh (middleTa "pad.move")) = [.cin] ∧
    winners (fresh (middleTa "dīp.shine")) = [.cin,.sic] ∧
    winners {bare "dīp.shine" with next := .lung .para .second .pl} = [.sic] ∧
    winners (fresh cow) = [.cin,.ksa] ∧
    winners {fresh cow with meaning := .object} = [.cin] ∧
    winners {fresh (middleTa "rudhir.obstruct") with meaning := .objectAgent} = [.sic] ∧
    winners {fresh (middleTa "tap.heat") with meaning := .action} = [.cin] ∧
    winners {fresh (middleTa "tap.heat") with meaning := .action,senses := [.regret]} = [.sic] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def establish : Input :=
  {root := .nic "sthā",preverbs := ["prati"],current := none,vedic := true}

private def passage (id : Nat) : Citation :=
  ⟨true,[⟨"pratiṣṭhāpayām".toList,some (lexical establish),7,none⟩,
    ⟨"akaḥ".toList,some VedicGerundives.kr,id,some ⟨.aorist,"tip"⟩⟩]⟩

/-- Maitrāyaṇī Saṃhitā 3.6.5 as in VedicGerundives.usageControls.
Changing just the second predicate index loses the extra construction. -/
theorem change_owner :
    (aorists establish [passage 7]).map (fun t => (t.2.source,t.2.slot)) =
      [(.nic "sthā",.can),(.lex "kṛñ",.an)] ∧
    (aorists establish [passage 8]).map (fun t => (t.2.source,t.2.slot)) =
      [(.nic "sthā",.can)] ∧
    (aorists {bare "vid.know" with vedic := true,next := .lung .para .third .pl} []).map
      Prod.fst = [none,some ("vid".toList,"akran".toList)] := by
  exact ⟨rfl,rfl,rfl⟩

/-! ## Establish the ordinary class signs before testing vyatyaya

Consider independent lexical entries of regular bhvādi, divādi and
kryādi, together with dhivi and kṛvi after num. Include the yas
options. Other lexical alternatives such as 70, 75, 76 and 82,
special class transfers and lopa are outside this comparison. The
next suffix and spelling are given at the respective steps. In
particular hi is already the imperative ending. As in the Sanskrit
explanation of 84, Vedic usage drops the consonant condition of 83.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.80.htm
* https://sanskritvidya.com/panini/3/1/84
-/

def regular (x : Input) :=
  x.gana == .bhu && x.root != .lex "dhivi.please" && x.root != .lex "kṛvi.harmMake"

def defaults (x : Input) :=
  (regular x && run sap (trial x .sap)) ||
  (run unprefixed (trial x .sap) || run samYas (trial x .sap))

def OrdinaryA (x : Input) :=
  Stem x ∧ ((x.gana = .bhu ∧ x.root ≠ .lex "dhivi.please" ∧ x.root ≠ .lex "kṛvi.harmMake") ∨
    (x.root = .lex "yasu.effort" ∧ (x.preverbs = [] ∨ ∃ p, x.preverbs = p ++ ["sam"])))

private theorem other (x : Input) (m k : PastStems.Marker) :
    Gives (trial x m) k ↔ m = k := by simp [Gives,StringAt,trial,execute,shape]

theorem defaults_iff (x : Input) : defaults x ↔ OrdinaryA x := by
  simp only [defaults,regular,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    exactSap.iff_spec,exactUnprefixed.iff_spec,exactSamYas.iff_spec,Sap,Unprefixed,SamYas,
    tx,other,or_true,and_true,OrdinaryA,← and_or_left,and_assoc]
  simp only [and_or_left,and_assoc,and_left_comm,and_comm]

def hasSna (x : Input) : Input := {x with current := some (trial x .sna).out.slot}

def imperativeChoices (x : Input) :=
  let y := hasSna x
  let regularChange := run sanac (trial y .sanac)
  let vedicChange := run sayac (trial y .sayac)
  if vedicChange then [PastStems.Marker.sayac,.sanac]
  else if regularChange then [.sanac] else [.sna]

def AfterSna (x : Input) (m : PastStems.Marker) :=
  (m = .sayac ∧ x.next = .hi ∧ x.vedic = true) ∨
  (m = .sanac ∧ x.next = .hi ∧ (x.vedic = true ∨ ConsonantFinal x.form)) ∨
  (m = .sna ∧ (x.next = .hi → x.vedic ≠ true ∧ ¬ ConsonantFinal x.form))

theorem imperative_iff_here {x : Input} (h : Stem x) (m : PastStems.Marker) :
    m ∈ imperativeChoices x ↔ AfterSna x m := by
  have site : Imperative (hasSna x) ↔ x.next = .hi :=
    (and_iff_right h.2).trans (and_iff_right rfl)
  have v : run sayac (trial (hasSna x) .sayac) ↔ x.next = .hi ∧ x.vedic = true := by
    rw [exactSayac.iff_spec,Sayac,or_iff_left_of_imp (fun _ => proposed ..),
      and_iff_left (proposed ..),tx,site]
    rfl
  have r : run sanac (trial (hasSna x) .sanac) ↔ x.next = .hi ∧ ConsonantFinal x.form := by
    rw [exactSanac.iff_spec,Sanac,and_iff_left (proposed ..),tx,site]
    rfl
  by_cases e : x.next = .hi
  · by_cases a : x.vedic = true
    · simp [imperativeChoices,v.mpr ⟨e,a⟩,AfterSna,e,a]
    · have no : ¬ run sayac (trial (hasSna x) .sayac) := fun t => a (v.mp t).2
      by_cases b : ConsonantFinal x.form
      · simp [imperativeChoices,no,r.mpr ⟨e,b⟩,AfterSna,e,a,b]
      · have nr : ¬ run sanac (trial (hasSna x) .sanac) := fun t => b (r.mp t).2
        simp [imperativeChoices,no,nr,AfterSna,e,a,b]
  · have no : ¬ run sayac (trial (hasSna x) .sayac) := fun t => e (v.mp t).1
    have nr : ¬ run sanac (trial (hasSna x) .sanac) := fun t => e (r.mp t).1
    simp [imperativeChoices,no,nr,AfterSna,e]

def standard (x : Input) :=
  (if defaults x then [(trial x .sap).out] else []) ++
  forClass .div .syan x ++ replaceV x ++
  if run (forClass .kri .sna) (trial x .sna) then
    (imperativeChoices x).map fun m => (trial x m).out
  else []

def Ordinary (x : Input) (w : Word) :=
  (OrdinaryA x ∧ Gives ⟨x,w⟩ .sap) ∨
  (Stem x ∧ x.gana = .div ∧ Gives ⟨x,w⟩ .syan) ∨
  (Stem x ∧ (x.root = .lex "dhivi.please" ∨ x.root = .lex "kṛvi.harmMake") ∧
    ∃ p, spell x.form = p ++ [.c "v"] ∧ StringAt ⟨x,w⟩ (p ++ [.v .a]) [] .u) ∨
  ((Stem x ∧ x.gana = .kri) ∧ AfterSna x w.slot ∧ Gives ⟨x,w⟩ w.slot)

theorem ordinary_iff (x : Input) (w : Word) : w ∈ standard x ↔ Ordinary x w := by
  have div : w ∈ forClass .div .syan x ↔ Divadi ⟨x,w⟩ :=
    (run_iff _ ⟨x,w⟩).symm.trans (exactDivadi.iff_spec _)
  have v : w ∈ replaceV x ↔ ReplaceV ⟨x,w⟩ :=
    (run_iff _ ⟨x,w⟩).symm.trans (exactReplaceV.iff_spec _)
  have k : run (forClass .kri .sna) (trial x .sna) ↔ Stem x ∧ x.gana = .kri := by
    rw [exactKryadi.iff_spec,Kryadi,and_iff_left (proposed ..),tx]
  have plain : w = (trial x .sap).out ↔ Gives ⟨x,w⟩ .sap := shape_iff ⟨x,w⟩ _ _ _ _
  simp only [standard,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,defaults_iff,
    plain,div,v,k,or_assoc,Ordinary]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro h
  rw [List.mem_map]
  constructor
  · rintro ⟨m,s,rfl⟩
    exact ⟨(imperative_iff_here h.1 m).mp s,proposed x m⟩
  · rintro ⟨a,b⟩
    exact ⟨w.slot,(imperative_iff_here h.1 _).mpr a,((shape_iff ..).mpr b).symm⟩

/-! ## Evidence for a departure from the ordinary sign

Compare agent loṭ (hi or third singular tu) and laṭ tip. Use lexical
keys as address identifiers, SLP1 for the normalized texts. The
paradigm supplies the stem consequent on each hypothesized sign chain,
as in VedicAlternation. A second ordinary analysis at the *same* slot
must be excluded alongside the one being changed. A corpus with no
matching reading gives no evidence of vyatyaya.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.85.htm
-/

namespace Variation
open VedicAlternation (Evidence Feature Sign Text Replacement)

structure Study where
  input : Input
  evidence : Evidence
  paradigm : List (VedicAlternation.Feature × Text)

def tag (w : Word) : VedicAlternation.Feature :=
  .signs [match w.slot with
    | .sap => .sap | .syan => .syan | .u => .u | .sna => .sna
    | .sanac => .sanac | .sayac => .sayac
    | _ => .cli]

def thirdSlot : Batch.B063.Slot := ⟨.parasmai,.third,.sg⟩
def secondSlot : Batch.B063.Slot := ⟨.parasmai,.second,.sg⟩

def aligned (s : Study) :=
  let addr := s.evidence.atSite
  s.input.vedic && s.input.root == .lex addr.lexeme.base && addr.lexeme.history.isEmpty &&
    [(Following.hi,VedicAlternation.Target.personal .lot secondSlot),
     (.other "tu",.personal .lot thirdSlot),(.other "tip",.personal .lat thirdSlot)].contains
       (s.input.next,addr.target)

def Aligned (s : Study) :=
  let addr := s.evidence.atSite
  s.input.vedic = true ∧ s.input.root = .lex addr.lexeme.base ∧ addr.lexeme.history = [] ∧
    ((s.input.next = .hi ∧ addr.target = .personal .lot secondSlot) ∨
     (s.input.next = .other "tu" ∧ addr.target = .personal .lot thirdSlot) ∨
     (s.input.next = .other "tip" ∧ addr.target = .personal .lat thirdSlot))

theorem aligned_iff (s : Study) : aligned s ↔ Aligned s := by
  simp [aligned,Aligned,and_assoc]

def site (s : Study) (w : Word) : VedicAlternation.Variation :=
  {evidence := s.evidence,usual := tag w,furtherOrdinary := (standard s.input).map tag,
   paradigm := s.paradigm,
   verbalFrame := some ⟨s.evidence.atSite.lexeme,true,
     if s.input.next = .other "tip" then .lat else .lot⟩,
   sarva := s.input.sarva,agent := asAgent s.input}

def readings (s : Study) :=
  if aligned s then
    (standard s.input).flatMap fun w => (VedicAlternation.changes (site s w)).map (w,·)
  else []

def Departure (s : Study) (w : Word) (r : Replacement) :=
  Aligned s ∧ Ordinary s.input w ∧ s.evidence.vedic ∧
  r.address = s.evidence.atSite ∧ r.before = tag w ∧
  VedicAlternation.field r.after = .signs ∧ VedicAlternation.SizeOK r.after ∧
  (∀ v, Ordinary s.input v → tag v ≠ r.after) ∧
  ∃ t, (r.after,t) ∈ s.paradigm ∧
    VedicAlternation.Cited s.evidence (VedicAlternation.spell t r.after) ∧
    r.text = s.evidence.left ++ (VedicAlternation.spell t r.after ++ s.evidence.right)

private theorem valid {s : Study} {w : Word} (h : Ordinary s.input w) :
    VedicAlternation.Context (site s w) := by
  have ok : Stem s.input := by
    rcases h with ⟨⟨e,_⟩,_⟩|⟨e,_⟩|⟨e,_⟩|⟨⟨e,_⟩,_⟩ <;> exact e
  refine ⟨fun _ => ⟨_,rfl,.inl rfl,rfl⟩,fun _ => ⟨ok.1.1,(asAgent_iff ..).mpr ok.2⟩,?_⟩
  change VedicAlternation.position (tag w) = .objectOrAction → _
  unfold tag
  cases w.slot <;> intro bad <;> contradiction

theorem changed_iff {s : Study} {w : Word} (h : Ordinary s.input w) (r : Replacement) :
    r ∈ VedicAlternation.changes (site s w) ↔
    s.evidence.vedic ∧ r.address = s.evidence.atSite ∧ r.before = tag w ∧
    VedicAlternation.field r.after = .signs ∧ VedicAlternation.SizeOK r.after ∧
    (∀ v, Ordinary s.input v → tag v ≠ r.after) ∧
    ∃ t, (r.after,t) ∈ s.paradigm ∧
      VedicAlternation.Cited s.evidence (VedicAlternation.spell t r.after) ∧
      r.text = s.evidence.left ++ (VedicAlternation.spell t r.after ++ s.evidence.right) := by
  have eq : r ∈ VedicAlternation.changes (site s w) ↔
      VedicAlternation.vyatyaya ⟨site s w,r⟩ := List.contains_iff_mem.symm
  rw [eq,VedicAlternation.exactExchange.iff_spec]
  have no : (r.after ≠ tag w ∧ r.after ∉ (standard s.input).map tag) ↔
      ∀ v, Ordinary s.input v → tag v ≠ r.after := by
    simp only [List.mem_map,ordinary_iff,not_exists,not_and]
    exact and_iff_right_of_imp fun e => Ne.symm (e w h)
  simp only [VedicAlternation.Substitution,valid h,true_and]
  rw [← no,and_assoc]
  rfl

-- connects: Panini.Certified.PastStems | Panini.Certified.VedicAlternation | Variation.readings_iff | Only a cited departure outside the entire ordinary sign set can be a marker transposition.
theorem readings_iff (s : Study) (w : Word) (r : Replacement) :
    (w,r) ∈ readings s ↔ Departure s w r := by
  simp only [readings,List.mem_ite_nil_right,aligned_iff,List.mem_flatMap,List.mem_map,
    Prod.mk.injEq,ordinary_iff,Departure]
  constructor
  · rintro ⟨a,v,h,t,b,rfl,rfl⟩
    exact ⟨a,h,(changed_iff h _).mp b⟩
  · rintro ⟨a,h,b⟩
    exact ⟨a,w,h,r,(changed_iff h _).mpr b,rfl,rfl⟩

end Variation

theorem standard_controls :
    (standard yas).map Word.slot = [.sap,.syan] ∧
    (standard {yas with preverbs := ["sam","pra"]}).map Word.slot = [.syan] ∧
    (standard {yas with preverbs := ["pra","sam"]}).map Word.slot = [.sap,.syan] ∧
    standard please = [shape please [.c "dh",.v .i,.c "n",.v .a] [] .u] ∧
    standard {please with form := .vocalized [.c "dh"] .i ["n"]} = [] ∧
    (standard (fresh steal)).map Word.slot = [.sanac] ∧
    (standard (fresh buy)).map Word.slot = [.sna] ∧
    (standard {fresh buy with vedic := true}).map Word.slot = [.sayac,.sanac] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def lead : Variation.Study :=
  let a : VedicAlternation.Address :=
    ⟨"Kāśikā","3.1.85","lead",⟨"nI",[]⟩,.personal .lot Variation.thirdSlot⟩
  ⟨{finiteExample "nI" with vedic := true,next := .other "tu"},
   ⟨true,a,[],"tu".toList,[(a,"nesatu".toList)]⟩,
   [(.signs [.sap],"ne".toList),(.signs [.sip,.sap],"ne".toList)]⟩

private def yasContrast : Variation.Study :=
  let a : VedicAlternation.Address :=
    ⟨"control","1","effort",⟨"yasu.effort",[]⟩,.personal .lat Variation.thirdSlot⟩
  ⟨{yas with vedic := true},⟨true,a,[],"ti".toList,[(a,"yasati".toList)]⟩,
    [(.signs [.sap],"yas".toList)]⟩

/-- Nyāsa's neṣatu at the normalized comparison stage. The synthetic
yas control with matching text is still an ordinary option. -/
theorem exchange_controls :
    (Variation.readings lead).map (fun r => r.2.after) = [.signs [.sip,.sap]] ∧
    Variation.readings {lead with evidence := {lead.evidence with corpus := []}} = [] ∧
    Variation.readings yasContrast = [] ∧
    (Variation.readings {yasContrast with input := {yasContrast.input with preverbs := ["pra"]}}).length = 1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## A leṭ boundary with two normalized observations per reading

On the no-sip path ask which of the above ordinary class signs can
continue. We restrict that question to a sārvadhātuka treatment at
the relevant diagnostic. Each reading supplies two normalizations
of the same occurrence. One isolates the boundary of sip (other
operations, including any class sign, already normalized away there).
The second records the actual text at the separate class diagnostic.
Its two predictions are supplied independently. As in VedicAlternation
we assume the analyses and normalizations of the corpus are valid.
The two checks may not pool evidence across occurrences. The positive
sip path stops at the inserted s and its p marker.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.34.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/

namespace LetStudy
open VedicAlternation (Address Text SipSite Probe Test)

structure Row where
  atSite : Address
  boundary : Text
  diagnostic : Text

structure Study where
  key : String
  gana : PastStems.Class
  form : Spelling
  preverbs : List String
  vedic : Bool
  slot : Batch.B063.Slot
  address : Address
  left : Text
  right : Text
  contrast : Test
  rows : List Row

def probe (s : Study) (r : Row) : Probe :=
  ⟨.dhatoh,⟨s.vedic,s.address,[],[],[(r.atSite,r.diagnostic)]⟩,
    s.contrast,[],[.sarvadhatuka]⟩

def boundary (s : Study) (r : Row) : SipSite :=
  ⟨⟨⟨s.key,[]⟩,true,.letVedic⟩,s.slot,
   ⟨s.vedic,s.address,s.left,s.right,[(r.atSite,r.boundary)]⟩⟩

def stemSite (s : Study) (sarva : Bool) : Input :=
  {root := .lex s.key,gana := s.gana,preverbs := s.preverbs,form := s.form,vedic := s.vedic,
   current := none,next := .other "leṭ",sarva := sarva}

inductive Outcome where
  | inserted (letters markers : Text)
  | continued (w : Word)
  deriving DecidableEq

def one (s : Study) (r : Row) :=
  let b := boundary s r
  let first := if VedicAlternation.sip ⟨b,VedicAlternation.insert b (['s'],['p'])⟩
    then [Outcome.inserted ['s'] ['p']] else []
  let next := if VedicAlternation.sip ⟨b,VedicAlternation.insert b ([],[])⟩ then
      (standard (stemSite s (VedicAlternation.assign (probe s r)))).map Outcome.continued
    else []
  first ++ next

def results (s : Study) := s.rows.flatMap (one s)

def Matches (s : Study) (r : Row) :=
  s.vedic = true ∧ s.address.target = .personal .letVedic s.slot ∧
    s.address.lexeme = ⟨s.key,[]⟩ ∧ r.atSite = s.address

def Supported (s : Study) (r : Row) (o : Outcome) :=
  Matches s r ∧
    ((r.boundary = s.left ++ ('s' :: s.right) ∧ o = .inserted ['s'] ['p']) ∨
     (r.boundary = s.left ++ s.right ∧ r.diagnostic = s.contrast.fromSarva ∧
      ∃ w, Ordinary (stemSite s true) w ∧ o = .continued w))

private theorem sip_yes (s : Study) (r : Row) :
    let b := boundary s r
    VedicAlternation.sip ⟨b,VedicAlternation.insert b (['s'],['p'])⟩ ↔
      Matches s r ∧ r.boundary = s.left ++ ('s' :: s.right) := by
  simp [VedicAlternation.exactSip.iff_spec,VedicAlternation.SipSpec,VedicAlternation.insert,
    VedicAlternation.Cited,boundary,RootFormation.Verbal,Matches,and_assoc]

private theorem sip_no (s : Study) (r : Row) :
    let b := boundary s r
    VedicAlternation.sip ⟨b,VedicAlternation.insert b ([],[])⟩ ↔
      Matches s r ∧ r.boundary = s.left ++ s.right := by
  simp [VedicAlternation.exactSip.iff_spec,VedicAlternation.SipSpec,VedicAlternation.insert,
    VedicAlternation.Cited,boundary,RootFormation.Verbal,Matches,and_assoc]

private theorem diagnostic {s : Study} {r : Row} (h : Matches s r) :
    VedicAlternation.assign (probe s r) ↔ r.diagnostic = s.contrast.fromSarva := by
  rw [VedicAlternation.exactClasses.iff_spec]
  simp [VedicAlternation.Assignment,VedicAlternation.Cited,probe,h.1,h.2.1,h.2.2.2,
    ← VedicAlternation.analyses_iff,VedicAlternation.analyses,VedicAlternation.interpretations]

private theorem no_stem (s : Study) (w : Word) : ¬ Ordinary (stemSite s false) w := by
  simp [Ordinary,OrdinaryA,Stem,Vacant,stemSite]

theorem one_iff (s : Study) (r : Row) (o : Outcome) : o ∈ one s r ↔ Supported s r o := by
  simp only [one,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,sip_yes,sip_no,
    List.mem_map,ordinary_iff,Supported]
  constructor
  · rintro (⟨⟨m,b⟩,e⟩|⟨⟨m,b⟩,w,h,e⟩)
    · exact ⟨m,.inl ⟨b,e⟩⟩
    · cases a : VedicAlternation.assign (probe s r) with
      | false => rw [a] at h; exact (no_stem s w h).elim
      | true =>
        rw [a] at h
        exact ⟨m,.inr ⟨b,(diagnostic m).mp a,w,h,e.symm⟩⟩
  · rintro ⟨m,⟨b,e⟩|⟨b,d,w,h,e⟩⟩
    · exact .inl ⟨⟨m,b⟩,e⟩
    · rw [(diagnostic m).mpr d]
      exact .inr ⟨⟨m,b⟩,w,h,e.symm⟩

-- connects: Panini.Certified.VedicAlternation | Panini.Certified.PastStems | LetStudy.results_iff | The class diagnostic of the same reading supplies the vacant sārvadhātuka environment after an evidenced absence of sip.
theorem results_iff (s : Study) (o : Outcome) :
    o ∈ results s ↔ ∃ r ∈ s.rows, Supported s r o := by
  simp only [results,List.mem_flatMap,one_iff]

private def pat : Study :=
  let a : Address := ⟨"Kāśikā","3.1.34","fall",⟨"pat",[]⟩,.personal .letVedic Variation.thirdSlot⟩
  ⟨"pat",.bhu,.vocalized [.c "p"] .a ["t"],[],true,Variation.thirdSlot,a,
    "pat".toList,"Ati".toList,⟨"pata".toList,"pat".toList⟩,
    [⟨a,"patAti".toList,"pata".toList⟩]⟩

private def jus : Study :=
  let a : Address := ⟨"Kāśikā","3.1.34","enjoy",⟨"juz",[]⟩,.personal .letVedic Variation.thirdSlot⟩
  ⟨"juz",.bhu,.vocalized [.c "j"] .u ["ṣ"],[],true,Variation.thirdSlot,a,
    "juz".toList,"at".toList,⟨"joza".toList,"juz".toList⟩,
    [⟨a,"juzsat".toList,"juz".toList⟩]⟩

/-- The sip boundaries are the normalized examples in VedicAlternation.
The second observations are test data. Neither of the last two rows
can supply both observations, though their joint projections could. -/
theorem evidence_controls :
    results jus = [.inserted ['s'] ['p']] ∧
    results pat = [.continued (trial (stemSite pat true) .sap).out] ∧
    results {pat with vedic := false} = [] ∧
    results {pat with rows := [⟨pat.address,"patAti".toList,"pat".toList⟩,
      ⟨pat.address,"other".toList,"pata".toList⟩]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end LetStudy
end Panini.Whole.PastStemChoice
