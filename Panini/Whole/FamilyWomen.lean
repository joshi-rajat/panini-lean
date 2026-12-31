import Panini.Certified.FamilyNames
import Panini.Certified.FeminineDerivations
import Panini.Whole.Pass

/-!
# Patronymics from one genitive, including feminine Vataṇḍa

Kāśikāvṛtti, Puṣpā, 4.1.15,18,41,73,92–95,104–114,116–121
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
In particular the three contrasting feminine stems under 109, the
paired lineage restrictions under 106–108, the two readings of Śuṅga
under 117, and the scope of vā and ca under 118–119. For the restricted
surface conventions see also the derivations in Batch.B069.

Domain: one chosen taddhita formation on the original genitive,
with the intended rank and lineage already analyzed. Keys are the
lexemes below in the indicated readings. We distinguish a feminine
source (ṭāp analysis) from a female descendant. Masculine outputs are
unaccented stems. For female descendants we implement only Vataṇḍa
gotra, including the feminine return from young descent. No claim
about additional gaṇas, vārttikas, 115's maternal compounds, special
readings outside this comparison, inflection or school variants.

The decision procedure never searches a derivation tree recursively.
Six one-slot candidates are tested once, with a single fallback on total
failure. Each winner receives one loss test and at most two subsequent
feminine awards. String operations recurse on shorter lists in B069.
-/

namespace Panini.Whole.FamilyWomen
open Panini.Certified Panini.Batch
open FamilyNames
open FeminineDerivations

inductive Token where
  | yanj | an | inj | dhak | anj | phanj
  deriving DecidableEq, Repr

def Token.mark : Token → B068.Affix
  | .yanj => .«yañ»
  | .an => .«aṇ»
  | .inj => .«iñ»
  | .dhak => .«ḍhak»
  | .anj => .«añ»
  | .phanj => .«phañ»

def inventory : List Token := [.yanj,.an,.inj,.dhak,.anj,.phanj]

theorem exhaustive (t : Token) : t ∈ inventory := by cases t <;> decide

/-- These are supplied lexical senses. Pīlā and Dattā are proper
names even though they have just two vowels. Śuṅgā is the feminine
recension in 117. Nakula is the Kuru example, Urva the sage. -/
def feminineKeys := ["pīlā","dattā","yamunā","śikṣitā","suparṇā","kanyā","śuṅgā"]
def keys := ["vataṇḍa","taṇḍa","madhu","babhru","bodha","urva","putra",
  "aśva","bharga","prauṣṭha","nakula","vikarṇa","śuṅga","chagala","maṇḍūka"] ++
  feminineKeys

def asName (f : Family) : FamilyNames.Name :=
  ⟨f, if f.stem == "yamunā" then some .river
      else if ["pīlā","dattā","śikṣitā"].contains f.stem then some .woman else none,
   B069.vrddha f.stem, if feminineKeys.contains f.stem then .feminine "ṭāp" else .basic⟩

def asOrigin (f : Family) : FamilyNames.Origin :=
  ⟨f, f.stem == "urva", if f.stem == "nakula" then .kuru else .other⟩

def Valid (f : Family) :=
  Eligible f ∧ f.history = [] ∧ f.stem ∈ keys ∧
    (f.feminine = true → f.stem = "vataṇḍa" ∧ Gotra f)

def valid (f : Family) :=
  start f && f.history.isEmpty && keys.contains f.stem &&
    (!f.feminine || (f.stem == "vataṇḍa" && gotra f))

theorem valid_iff (f : Family) : valid f ↔ Valid f := by
  cases e : f.feminine <;> simp [valid, Valid, start_iff, gotra_iff, e, and_assoc]

/-- Every rule is queried with the same source occurrence. Kanyā is
changed in the aṇ branch alone, before the first-vowel operation. -/
def body (f : Family) (t : Token) :=
  if f.stem == "kanyā" && t == .an then "kanīna" else f.stem

def ask (f : Family) (t : Token) : Ask :=
  ⟨f, .attach f.source (body f t) (.known t.mark)⟩

def doubleEntry (f : Family) (t : Token) :=
  let q := ask f t
  Descent.garga ⟨q,none⟩ || Descent.river ⟨q,false,[]⟩

def Listed (f : Family) (t : Token) :=
  let q := ask f t
  Descent.gargaSpec ⟨q,none⟩ ∨ Descent.riverSpec ⟨q,false,[]⟩

theorem lists_iff (f : Family) (t : Token) : doubleEntry f t ↔ Listed f t := by
  simp only [doubleEntry, Listed, Bool.or_eq_true, Descent.exactGarga.iff_spec,
    Descent.exactSiva.iff_spec]

/-- Vataṇḍa gotra compares the two gaṇa awards with 108. Outside that
collision, the 104–112 lineage rulings and the 113,116–119 exceptions
form one tier on these keys. 119 contributes the ordinary iñ as well.
Any of these more specific choices displaces the *whole* fallback. -/
def special (f : Family) (t : Token) :=
  let q := ask f t
  if gotra f && f.stem == "vataṇḍa" then doubleEntry f t && vatanda q
  else doubleEntry f t || Descent.first ⟨q,(asOrigin f).sage⟩ ||
    restrictedYanj q || angirasa q || Descent.horse ⟨q,true⟩ || bharga q ||
    nameStep ⟨asName f,q.answer⟩ || maiden q || laterPairs q || pila q || manduka q

def OtherGrant (f : Family) (t : Token) :=
  let q := ask f t
  Listed f t ∨ Descent.firstSpec ⟨q,(asOrigin f).sage⟩ ∨
  madhuReading q ∨ kapiReading q ∨ Descent.horseSpec ⟨q,true⟩ ∨ bhargaReading q ∨
  nameReading ⟨asName f,q.answer⟩ ∨ maidenReading q ∨ pairReading q ∨
  pilaReading q ∨ mandukaReading q

def Special (f : Family) (t : Token) :=
  ((Gotra f ∧ f.stem = "vataṇḍa") ∧ Listed f t ∧ vatandaReading (ask f t)) ∨
  (¬(Gotra f ∧ f.stem = "vataṇḍa") ∧ OtherGrant f t)

theorem special_iff (f : Family) (t : Token) : special f t ↔ Special f t := by
  have guard : (gotra f && f.stem == "vataṇḍa") = true ↔
      Gotra f ∧ f.stem = "vataṇḍa" := by simp [gotra_iff]
  unfold special
  dsimp only
  split
  · next h =>
    simp only [Special, guard.mp h, not_true, false_and, or_false, true_and,
      Bool.and_eq_true, lists_iff, exactVatanda.iff_spec]
  · next h =>
    have n := mt guard.mpr h
    simp only [Special,n,not_false_eq_true,false_and,false_or,true_and,
      OtherGrant,Bool.or_eq_true,lists_iff,Descent.exactBida.iff_spec,
      exactMadhu.iff_spec,exactAngirasa.iff_spec,Descent.exactHorse.iff_spec,
      exactBharga.iff_spec,exactName.iff_spec,exactMaiden.iff_spec,
      exactLaterPairs.iff_spec,exactPila.iff_spec,exactManduka.iff_spec,or_assoc]

/-- 114 overrides a possible 95, while 104 can itself displace 114.
120 is tested on the morphological source, even for a male descendant.
The final aṇ is the residual grant on Madhu and Babhru. -/
def ordinary (f : Family) : Token :=
  if marked ⟨asName f,attach f .«ḍhak»⟩ then .dhak
  else if originStep ⟨asOrigin f,attach f .«aṇ»⟩ then .an
  else if shortA ⟨f,attach f .«iñ»⟩ then .inj else .an

def SourceDhak (f : Family) := markedReading ⟨asName f,attach f .«ḍhak»⟩
def SourceAn (f : Family) := originReading ⟨asOrigin f,attach f .«aṇ»⟩
def SourceIn (f : Family) := shortReading ⟨f,attach f .«iñ»⟩

def Regular (f : Family) (t : Token) :=
  (SourceDhak f ∧ t = .dhak) ∨ (¬SourceDhak f ∧
    ((SourceAn f ∧ t = .an) ∨ (¬SourceAn f ∧
      ((SourceIn f ∧ t = .inj) ∨ (¬SourceIn f ∧ t = .an)))))

theorem ordinary_iff (f : Family) (t : Token) : t = ordinary f ↔ Regular f t := by
  unfold ordinary
  simp only [← exactMarked.iff_spec, ← exactOrigin.iff_spec, ← exactShortA.iff_spec,
    Regular, SourceDhak, SourceAn, SourceIn]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

def winners (f : Family) :=
  let more := inventory.filter (special f)
  if more.isEmpty then [ordinary f] else more

def choices (f : Family) : List Token := if valid f then winners f else []

def Wins (f : Family) (t : Token) :=
  Valid f ∧ (Special f t ∨ ((∀ u, ¬ Special f u) ∧ Regular f t))

theorem filter_iff (f : Family) (t : Token) :
    t ∈ inventory.filter (special f) ↔ Special f t := by
  simp only [List.mem_filter,exhaustive,true_and,special_iff]

theorem wins_iff (f : Family) (t : Token) : t ∈ choices f ↔ Wins f t := by
  simp only [choices,List.mem_ite_nil_right,valid_iff,Wins]
  apply and_congr_right
  intro _
  unfold winners
  dsimp only
  split
  · next e =>
    have ne : ∀ u, ¬ Special f u := by
      intro u hu
      have y := (filter_iff f u).mpr hu
      simp [List.isEmpty_iff.mp e] at y
    simp [ne,ordinary_iff]
  · next e =>
    have ex : ¬ (∀ u, ¬ Special f u) := by
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr e)
      exact fun h => h u ((filter_iff f u).mp hu)
    simp only [filter_iff,ex,false_and,or_false]

theorem has_winner {f : Family} (h : Valid f) : ∃ t, Wins f t := by
  by_cases hs : ∃ t, Special f t
  · obtain ⟨t,ht⟩ := hs
    exact ⟨t,h,.inl ht⟩
  · exact ⟨ordinary f,h,.inr ⟨fun t ht => hs ⟨t,ht⟩,(ordinary_iff ..).mp rfl⟩⟩

/-! ## The intersection, before and after luk

Both grant lists are actually consulted. To prove the reverse implication
below we need the two distinct lexical membership witnesses. The second
one also requires the negative clan premise. -/

theorem on_both_lists (f : Family) (e : Eligible f) (g : Gotra f)
    (w : f.stem = "vataṇḍa") (t : Token) :
    Special f t ↔ t = .yanj ∨ (f.clan ≠ .angirasa ∧ t = .an) := by
  have y : Listed f .yanj := by
    left
    refine ⟨e,g,.inr (.inl ?_),?_,?_,.inr ?_⟩
    · change Early.Lohita f.stem
      rw [w]
      exact (Early.lohita_iff _).mp (by decide)
    · change f.stem = "babhru" → _
      rw [w]
      exact fun h => False.elim (by revert h; decide)
    · change f.stem = "kapi" → _
      rw [w]
      exact fun h => False.elim (by revert h; decide)
    · simp [ask,body,Token.mark,attach]
  have a : f.clan ≠ .angirasa → Listed f .an := by
    intro n
    right
    refine ⟨e,.inl ?_,fun _ _ => n,.inr ⟨?_,.inr ?_⟩⟩
    · change f.stem ∈ Descent.sivaPlain
      rw [w]
      decide
    · change f.stem ≠ "triveṇī"
      rw [w]
      decide
    · simp [ask,body,w,Token.mark,attach]
  have eq : vatandaReading (ask f t) ↔ t = .yanj ∨ (f.clan ≠ .angirasa ∧ t = .an) := by
    cases t <;> simp [vatandaReading,ask,e,g,w,Offer,attach,body,Token.mark]
  constructor
  · rintro (⟨_,_,k⟩ | ⟨n,_⟩)
    · exact eq.mp k
    · exact False.elim (n ⟨g,w⟩)
  · intro h
    refine .inl ⟨⟨g,w⟩,?_,eq.mpr h⟩
    rcases h with rfl | ⟨n,rfl⟩
    · exact y
    · exact a n

theorem vatanda_winners {f : Family} (v : Valid f) (g : Gotra f)
    (w : f.stem = "vataṇḍa") (t : Token) :
    Wins f t ↔ t = .yanj ∨ (f.clan ≠ .angirasa ∧ t = .an) := by
  have eq := on_both_lists f v.1 g w
  have block : ¬ (∀ u, ¬ Special f u) := fun h => h .yanj ((eq _).mpr (.inl rfl))
  simp only [Wins,v,block,false_and,or_false,true_and]
  exact eq t

def lossQuery (f : Family) (t : Token) : Loss := ⟨ask f t,(body f t,[])⟩

theorem loss_iff (f : Family) (t : Token) :
    removeYanj (lossQuery f t) ↔
      Eligible f ∧ Gotra f ∧ f.stem = "vataṇḍa" ∧ f.clan = .angirasa ∧
      f.feminine = true ∧ t = .yanj := by
  rw [exactFeminineLoss.iff_spec]
  cases t <;> simp [lossReading,lossQuery,ask,body,Token.mark,attach,and_assoc]
  exact fun _ _ w _ _ => w

/-! ## Spelling and subsequent feminine selection

We use the same IAST convention as B069. A final short u in Madhu or
Babhru has the av outcome on the two branches in this excerpt, as in
Kāśikā 106. For phañ, Bharga has ṇ and Aśva has n (110–111).
For the ṣpha branch of Vataṇḍa we keep the intermediate āyana and the
ṣ marker for the distinct 4.1.41 test. No universal phonology is assumed.
-/

def core (b : String) :=
  String.mk (B069.strengthen b.toList.dropLast) ++
    if b.toList.getLast? == some 'u' then "av" else ""

def tail (b : String) : Token → String
  | .an | .anj => "a"
  | .inj => "i"
  | .yanj => "ya"
  | .phanj => if b == "bharga" then "āyaṇa" else "āyana"
  | .dhak => "eya"

def stem (b : String) (t : Token) := core b ++ tail b t

def dropA (s : String) := String.mk s.toList.dropLast
def addI (s : String) := dropA s ++ "ī"
def extendSpha (s : String) := dropA s ++ "āyana"

def afterLoss (b : String) : LineageTerms.Input :=
  ⟨{word := b, taddhitaLuk := true},.yanjLuk,.lineage,b,.ngIn⟩

def afterAn (s : String) : Sources.Candidate :=
  ⟨{word := s},[⟨.suffix "aṇ" "a",['ṇ'],false,true⟩],s,.ngip⟩

def afterYanj (b s : String) : Feminines.Query :=
  ⟨{word := s, source := b, suffixName := "yañ", offspring := true},s,.taddhitaSpha⟩

def afterSpha (s : String) : ClassTerms.Lexicon :=
  ⟨{word := s,terminal := [⟨.affix,['ṣ']⟩]},[],s,.ngis⟩

inductive Ending where
  | plain | lukNgin | ngip | sphaNgis
  deriving DecidableEq, Repr

def lowered (b : String) : List (Ending × String) :=
  if LineageTerms.grant (afterLoss b) then [(.lukNgin,addI b)] else []

def retained (b : String) (t : Token) : List (Ending × String) :=
  let s := stem b t
  match t with
  | .yanj =>
    let next := extendSpha s
    if Feminines.run Early.allSchools (afterYanj b s) && ClassTerms.marked (afterSpha next)
    then [(.sphaNgis,addI next)] else []
  | .an => if Sources.twelve (afterAn s) then [(.ngip,addI s)] else []
  | _ => []

/-- Unsuccessful downstream tests produce no word. The progress proof
below rules this out for *every* winning token, including both readings
outside the Āṅgirasa lineage. -/
def finish (f : Family) (t : Token) : List (Ending × String) :=
  if removeYanj (lossQuery f t) then lowered (body f t)
  else if f.feminine then retained (body f t) t
  else [(.plain,stem (body f t) t)]

theorem lowered_word : lowered "vataṇḍa" = [(.lukNgin,"vataṇḍī")] := by
  have n : LineageTerms.grantSpec (afterLoss "vataṇḍa") := by
    refine ⟨⟨⟨rfl,rfl⟩,rfl⟩,.inl ⟨.inr (.inr (.inl rfl)),.inl ?_⟩,rfl,
      .inr ⟨by decide,by decide,rfl⟩⟩
    decide
  rw [lowered, if_pos ((LineageTerms.exactNgin.iff_spec _).mpr n)]
  rfl

theorem retained_an_word : retained "vataṇḍa" .an = [(.ngip,"vātaṇḍī")] := by
  have a : Sources.twelveSpec (afterAn "vātaṇḍa") := by
    refine ⟨⟨rfl,rfl⟩,⟨"vātaṇḍ".toList,rfl⟩,⟨_,List.mem_singleton_self _,rfl,rfl,
      .inr ⟨"aṇ","a",rfl,.inr (.inl rfl)⟩⟩,rfl,rfl⟩
  change (if Sources.twelve (afterAn "vātaṇḍa") then [(Ending.ngip,addI "vātaṇḍa")]
          else []) = _
  rw [if_pos ((Sources.exactTwelve.iff_spec _).mpr a)]
  rfl

theorem retained_yanj_word : retained "vataṇḍa" .yanj = [(.sphaNgis,"vātaṇḍyāyanī")] := by
  have y : Early.universal (afterYanj "vataṇḍa" "vātaṇḍya") :=
    ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl,rfl,⟨"vātaṇḍy".toList,rfl⟩⟩,
      .inl ((Early.lohita_iff _).mp (by decide)),rfl⟩
  have z : ClassTerms.markedSpec (afterSpha "vātaṇḍyāyana") :=
    ⟨⟨⟨rfl,rfl⟩,rfl⟩,.inr ⟨by decide,_,List.mem_singleton_self _,by decide⟩,rfl⟩
  change (if Feminines.run Early.allSchools (afterYanj "vataṇḍa" "vātaṇḍya") &&
      ClassTerms.marked (afterSpha "vātaṇḍyāyana")
    then [(Ending.sphaNgis,addI "vātaṇḍyāyana")] else []) = _
  rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨(Early.exactLohita.iff_spec _).mpr y,
    (ClassTerms.exactMarked.iff_spec _).mpr z⟩)]
  rfl

/-- Independent target forms for 109. Crucially an unstrengthened
initial a distinguishes the luk derivative from the outside aṇ branch. -/
def Female (f : Family) (t : Token) (e : Ending) (s : String) :=
  (f.clan = .angirasa ∧ t = .yanj ∧ e = .lukNgin ∧ s = "vataṇḍī") ∨
  (f.clan ≠ .angirasa ∧
    ((t = .yanj ∧ e = .sphaNgis ∧ s = "vātaṇḍyāyanī") ∨
     (t = .an ∧ e = .ngip ∧ s = "vātaṇḍī")))

theorem feminine_finish {f : Family} {t : Token} (win : Wins f t)
    (sex : f.feminine = true) (e : Ending) (s : String) :
    (e,s) ∈ finish f t ↔ Female f t e s := by
  obtain ⟨w,g⟩ := win.1.2.2.2 sex
  have el := win.1.1
  have eq := (vatanda_winners win.1 g w t).mp win
  have b : body f t = "vataṇḍa" := by simp [body,w]
  have del : removeYanj (lossQuery f t) = true ↔ f.clan = .angirasa ∧ t = .yanj := by
    rw [loss_iff]
    simp only [el,g,w,sex,true_and]
  rcases eq with rfl | ⟨k,rfl⟩
  · by_cases k : f.clan = .angirasa
    · rw [finish,if_pos (del.mpr ⟨k,rfl⟩),b,lowered_word]
      simp [Female,k]
    · rw [finish,if_neg (fun h => k (del.mp h).1),if_pos sex,b,retained_yanj_word]
      simp [Female,k]
  · rw [finish,if_neg (fun h => k (del.mp h).1),if_pos sex,b,retained_an_word]
    simp [Female,k]

/-- Decomposition on the masculine side. An actual edited body
is supplied by the winning rule. This relation requires the appropriate
junction and exponent, independent of the suffix selector. -/
def Spells (f : Family) (t : Token) (word : String) :=
  ∃ base : String,
    ((f.stem = "kanyā" ∧ t = .an ∧ base = "kanīna") ∨
     (¬(f.stem = "kanyā" ∧ t = .an) ∧ base = f.stem)) ∧
    ∃ ending : String,
      (((t = .an ∨ t = .anj) ∧ ending = "a") ∨
       (t = .inj ∧ ending = "i") ∨ (t = .yanj ∧ ending = "ya") ∨
       (t = .dhak ∧ ending = "eya") ∨
       (t = .phanj ∧ ((base = "bharga" ∧ ending = "āyaṇa") ∨
         (base ≠ "bharga" ∧ ending = "āyana")))) ∧
      word = core base ++ ending

theorem spelling_iff (f : Family) (t : Token) (s : String) :
    s = stem (body f t) t ↔ Spells f t s := by
  cases t <;> by_cases h : f.stem = "kanyā" <;>
    simp [Spells,body,stem,tail,h]
  by_cases b : f.stem = "bharga" <;> simp [b]

def Outcome (f : Family) (t : Token) (e : Ending) (s : String) :=
  (f.feminine = false ∧ e = .plain ∧ Spells f t s) ∨
  (f.feminine = true ∧ Female f t e s)

theorem finish_iff {f : Family} {t : Token} (win : Wins f t) (e : Ending) (s : String) :
    (e,s) ∈ finish f t ↔ Outcome f t e s := by
  cases h : f.feminine
  · have no : ¬ removeYanj (lossQuery f t) = true := by rw [loss_iff]; simp [h]
    rw [finish, if_neg no, if_neg (by simp [h])]
    simp [h,Outcome,spelling_iff]
  · simp [Outcome,h,feminine_finish win h]

theorem no_dead_end {f : Family} {t : Token} (win : Wins f t) :
    ∃ e s, Outcome f t e s := by
  cases h : f.feminine
  · exact ⟨.plain,_,.inl ⟨h,rfl,(spelling_iff ..).mp rfl⟩⟩
  · obtain ⟨w,g⟩ := win.1.2.2.2 h
    rcases (vatanda_winners win.1 g w _).mp win with rfl | ⟨k,rfl⟩
    · by_cases k : f.clan = .angirasa
      · exact ⟨.lukNgin,_,.inr ⟨h,.inl ⟨k,rfl,rfl,rfl⟩⟩⟩
      · exact ⟨.sphaNgis,_,.inr ⟨h,.inr ⟨k,.inl ⟨rfl,rfl,rfl⟩⟩⟩⟩
    · exact ⟨.ngip,_,.inr ⟨h,.inr ⟨k,.inr ⟨rfl,rfl,rfl⟩⟩⟩⟩

abbrev Trace := Token × Ending

def Derivation (f : Family) (p : Trace) (s : String) :=
  Wins f p.1 ∧ Outcome f p.1 p.2 s

def run (f : Family) : List (Trace × String) :=
  (choices f).flatMap fun t => (finish f t).map fun r => ((t,r.1),r.2)

-- connects: Panini.Certified.FamilyNames | Panini.Certified.FeminineDerivations | complete | A single genitive source feeds competing marked patronymics, the loss of the winning yañ, and the surviving feminine suffix and stem.
theorem complete (f : Family) (p : Trace) (s : String) :
    (p,s) ∈ run f ↔ Derivation f p s := by
  obtain ⟨t,e⟩ := p
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨⟨a,b⟩,k,j⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at j
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := j
    have win := (wins_iff ..).mp hu
    exact ⟨win,(finish_iff win ..).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨t,(wins_iff ..).mpr h,List.mem_map.mpr ⟨(e,s),(finish_iff h ..).mpr k,rfl⟩⟩

theorem progress (f : Family) : Valid f ↔ ∃ p s, Derivation f p s := by
  constructor
  · intro h
    obtain ⟨t,k⟩ := has_winner h
    obtain ⟨e,s,l⟩ := no_dead_end k
    exact ⟨(t,e),s,k,l⟩
  · rintro ⟨_,_,win,_⟩
    exact win.1

def grammar : Pass Family Trace String where
  accepts := Valid
  allows := Derivation
  run := run
  checked := complete
  progress := progress

theorem survives (f : Family) (t : Token) :
    t ∈ choices f ↔ ∃ e s, ((t,e),s) ∈ run f := by
  simp only [complete,Derivation,wins_iff]
  constructor
  · intro h
    obtain ⟨e,s,k⟩ := no_dead_end h
    exact ⟨e,s,h,k⟩
  · rintro ⟨_,_,h,_⟩
    exact h

theorem female_words (f : Family) (sex : f.feminine = true) (s : String) :
    s ∈ grammar.outputs f ↔ Valid f ∧
      ((f.clan = .angirasa ∧ s = "vataṇḍī") ∨
       (f.clan ≠ .angirasa ∧ (s = "vātaṇḍyāyanī" ∨ s = "vātaṇḍī"))) := by
  rw [Pass.realizes]
  change (∃ p, Derivation f p s) ↔ _
  constructor
  · rintro ⟨⟨t,e⟩,win,⟨h,_⟩ | ⟨_,k⟩⟩
    · simp [sex] at h
    refine ⟨win.1,?_⟩
    rcases k with ⟨c,_,_,a⟩ | ⟨c,⟨_,_,b⟩ | ⟨_,_,d⟩⟩
    · exact .inl ⟨c,a⟩
    · exact .inr ⟨c,.inl b⟩
    · exact .inr ⟨c,.inr d⟩
  · rintro ⟨v,h⟩
    obtain ⟨w,g⟩ := v.2.2.2 sex
    have y : Wins f .yanj := (vatanda_winners v g w _).mpr (.inl rfl)
    rcases h with ⟨c,rfl⟩ | ⟨c,rfl | rfl⟩
    · exact ⟨(.yanj,.lukNgin),y,.inr ⟨sex,.inl ⟨c,rfl,rfl,rfl⟩⟩⟩
    · exact ⟨(.yanj,.sphaNgis),y,.inr ⟨sex,.inr ⟨c,.inl ⟨rfl,rfl,rfl⟩⟩⟩⟩
    · exact ⟨(.an,.ngip),(vatanda_winners v g w _).mpr (.inr ⟨c,rfl⟩),
        .inr ⟨sex,.inr ⟨c,.inr ⟨rfl,rfl,rfl⟩⟩⟩⟩

theorem bound (f : Family) : (run f).length ≤ 6 := by
  have cap : (choices f).length ≤ 6 := by
    unfold choices winners
    split
    · dsimp only
      split
      · simp
      · exact List.length_filter_le ..
    · decide
  have one (t : Token) : (finish f t).length ≤ 1 := by
    unfold finish
    split
    · unfold lowered
      split <;> simp
    split
    · cases t <;> simp only [retained] <;> first | exact Nat.zero_le _ | split <;> simp
    · simp
  unfold run
  refine Nat.le_trans ?_ cap
  generalize choices f = xs
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    have h := one t
    omega

private def woman (c : Clan) : Family :=
  {stem := "vataṇḍa",grade := .young,feminine := true,clan := c}

example : run (woman .angirasa) = [((.yanj,.lukNgin),"vataṇḍī")] := by decide
example : run (woman .other) =
    [((.yanj,.sphaNgis),"vātaṇḍyāyanī"),((.an,.ngip),"vātaṇḍī")] := by decide
example : run {woman .angirasa with governor := 7} = [] := by decide
example : run {woman .other with history := [⟨.gotra,.known .«yañ»⟩]} = [] := by decide
example : run {stem := "kanyā"} = [((.an,.plain),"kānīna")] := by decide
example : run {stem := "pīlā"} = [((.an,.plain),"paila"),((.dhak,.plain),"paileya")] := by decide
example : run {stem := "śuṅgā",clan := .bharadvaja} = [((.an,.plain),"śauṅga")] := by decide
example : run {stem := "śuṅgā",clan := .vatsa} = [((.dhak,.plain),"śauṅgeya")] := by decide
example : run {stem := "maṇḍūka"} = [((.an,.plain),"māṇḍūka"),
    ((.inj,.plain),"māṇḍūki"),((.dhak,.plain),"māṇḍūkeya")] := by decide

end Panini.Whole.FamilyWomen
