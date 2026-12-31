import Panini.Whole.Appetite
import Panini.Whole.DesireName
import Panini.Whole.StriyaSurface
import Panini.Certified.PronounScope

/-!
# Which feminine ordinals can pattern with viśvā in the singular?

The inner count-completion analysis belongs to the numeral. The outer case
and number belong to the referents of the finished feminine. Two referents
can both be second, e.g. in separate series. We follow the non-pronominal
reading of 7.3.115 in the Nyāsa, excluding the alternative supplement for
tīya. In particular the sarvādi entry dvi does not make dvitīya a pronoun.

Appetite used tīya before a lesson suffix and NameTone before compound
accent. Here it supplies a free adjective. Unlike the ordinary yāṭ path in
DesireName we resolve two competitors and compare the *same* locative row
in the singular and dual. Ordinary lexical khaṭva and direct viśva are
the controls. There is no distal, vocative, compound or name analysis.

* Kāśikā on dvi, tri, and Nyāsa on ṭāp as evidence for the independent
  affix. We take the contraction tṛ after samprasāraṇa as in the
  Bālamanoramā, as a lexical realization, not a new derivation.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.54.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.55.htm
* Kāśikā on the gaṇa, number and ṭāp. Use the original short-a key for
  the gendered designation as discussed in Bālamanoramā on 7.3.114.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.27.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* Kāśikā on khaṭvāyai, viśvasyai and both ordinal dative pairs,
  Nyāsa on the exception to yāṭ and the alternative analysis of tīya.
  Normalize the online text's varying i/ī to the affix tīya.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.113.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.114.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.115.htm
* Kāśikā on khaṭvayoḥ, khaṭvāyām, and Nyāsa on augment priority at ām.
  The ordinal and viśvā locatives below are predictions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.105.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.116.htm

Only the four direct, simple readings under ordinary feminine formation
are in scope. Case, gender and referent count are supplied. We realize
dative singular and locative singular or dual at pause. The effective
substitution at ṅi follows DesireName. No contested nuṭ or suṭ at that
substitute, Vedic variation, accent or external sandhi is generated.
-/

namespace Panini.Whole.CallGrade
open Batch Certified
open B063 (Case Count)
open ObliqueGrade (Suffix)

inductive Origin where
  | simple (key : String)
  | ranked (numeral : String) (inner : Case) (reading : Numerals.Completion)

structure Input where
  fromBase : Origin
  row : Case
  count : Nat
  gender : B063.Gender := .feminine

inductive Head where
  | bed | universal | second | third
  deriving DecidableEq

def Head.front : Head → String
  | .bed => "khaṭv"
  | .universal => "viśv"
  | .second => "dvi" ++ "tīy"
  | .third => "tṛ" ++ "tīy"

def Head.key (h : Head) := h.front ++ "a"

def Source : Origin → Head → Prop
  | .simple w, h => (w = "khaṭva" ∧ h = .bed) ∨ (w = "viśva" ∧ h = .universal)
  | .ranked w c m, h => c = .gen ∧ m = .completesCount ∧
      ((w = "dvi" ∧ h = .second) ∨ (w = "tri" ∧ h = .third))

def identify : Origin → Option Head
  | .simple w =>
    if w = "khaṭva" then some .bed else if w = "viśva" then some .universal else none
  | .ranked w c m =>
    if Appetite.innerPlan w c m = some .tiya then
      some (if w = "tri" then .third else .second)
    else none

theorem identified (o : Origin) (h : Head) :
    identify o = some h ↔ Source o h := by
  cases o with
  | simple w =>
    by_cases b : w = "khaṭva"
    · subst w
      simp [identify,Source,eq_comm]
    · by_cases v : w = "viśva" <;> simp [identify,Source,b,v,eq_comm]
  | ranked w c m =>
    by_cases t : w = "tri"
    · subst w
      simp [identify,Source,Appetite.inner_iff,eq_comm (b := h),and_assoc]
    · simp [identify,Source,Appetite.inner_iff,t,eq_comm (b := h),and_assoc]

def candidate (h : Head) (g : B063.Gender) : Feminines.Stem :=
  {word := h.key, gender := g}

def form (i : Input) : Option Head :=
  (identify i.fromBase).bind fun h =>
    if Striya.introduce (candidate h i.gender) .aOrList then some h else none

-- connects: Panini.Whole.Appetite | Panini.Whole.StriyaGround | formed | A genitive count-completion grant supplies the actual short-a derivative on which the feminine gate is tested.
theorem formed (i : Input) (h : Head) :
    form i = some h ↔ Source i.fromBase h ∧ i.gender = .feminine := by
  have grant (k : Head) :
      Striya.introduce (candidate k i.gender) .aOrList = true ↔ i.gender = .feminine := by
    rw [Striya.introduction]
    have a : Feminines.Ends (candidate k i.gender) 'a' := ⟨k.front.data,rfl⟩
    simp [Striya.Grounded,a,Feminines.Feminine,candidate,Feminines.Ends,Head.key]
  simp only [form,Option.bind_eq_some,identified,Option.ite_none_right_eq_some,
    grant,Option.some.injEq]
  constructor
  · rintro ⟨_,a,b,rfl⟩
    exact ⟨a,b⟩
  · exact fun ⟨a,b⟩ => ⟨h,a,b,rfl⟩

inductive Cell where
  | single (s : Suffix) | two
  deriving DecidableEq

def Cell.row : Cell → Case
  | .single s => s.row
  | .two => .loc

def Cell.num : Cell → Count
  | .single _ => .sg
  | .two => .du

def Cell.tag (c : Cell) := B063.sup c.row c.num

def support (h : Head) : Striya.Base :=
  ⟨Derivation.Feminine.stem h.front .tap,.tap⟩

/-- The genitive dual has the same citation os. Only the locative
row is admitted for that ending. In the singular the recitation itself
must have the disappearing velar nasal and the required vowel. -/
def attach (h : Head) (r : Case) (n : Count) : Option Cell :=
  let u := (Striya.ending (support h) r n).head?
  match n with
  | .sg => (u.bind ObliqueGrade.parse).map .single
  | .du => if r = .loc ∧ u = some "os" then some .two else none
  | .pl => none

-- connects: Panini.Whole.StriyaSlot | Panini.Whole.ObliqueGrade | attached | The surviving recitation on the feminine support determines whether there is even a ṅit candidate.
theorem attached (h : Head) (r : Case) (n : Count) (c : Cell) :
    attach h r n = some c ↔ r = c.row ∧ n = c.num := by
  have a : Feminines.Nominal (support h).source := .inr (.inr (.inl rfl))
  simp only [attach,Striya.once _ _ _ a,List.head?_cons]
  cases n <;> cases c <;>
    simp [Cell.row,Cell.num,Option.map_eq_some,ObliqueGrade.parsed]
  all_goals cases r <;> decide

structure Port where
  head : Head
  cell : Cell
  deriving DecidableEq

def prepare (i : Input) : Option (String × Port) :=
  (form i).bind fun h =>
    (Integration.NumberCase.number? i.count).bind fun n =>
      (attach h i.row n).map fun c => (c.tag,⟨h,c⟩)

def Admitted (i : Input) (p : Port) :=
  Source i.fromBase p.head ∧ i.gender = .feminine ∧
  i.row = p.cell.row ∧ Nominal.Numbered i.count p.cell.num

def Domain (i : Input) := ∃ p, Admitted i p

-- connects: Panini.Whole.Attachment | Panini.Whole.StriyaSlot | prepared | The outer count selects a column independently of the numeral that supplied the ordinal.
theorem prepared (i : Input) (u : String) (p : Port) :
    prepare i = some (u,p) ↔ Admitted i p ∧ u = p.cell.tag := by
  rcases p with ⟨h,c⟩
  simp only [prepare,Option.bind_eq_some,formed,Nominal.column,Option.map_eq_some',
    attached,Prod.mk.injEq,Port.mk.injEq,Admitted]
  constructor
  · rintro ⟨_,⟨a,b⟩,_,k,_,⟨r,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨⟨a,b,r,k⟩,rfl⟩
  · rintro ⟨⟨a,b,r,k⟩,rfl⟩
    exact ⟨h,⟨a,b⟩,c.num,k,c,⟨r,rfl⟩,rfl,rfl,rfl⟩

def first : Pass Input String Port where
  accepts := Domain
  allows i u p := Admitted i p ∧ u = p.cell.tag
  run i := (prepare i).toList
  checked i u p := by simp [Option.mem_def,prepared]
  progress i := by
    constructor
    · rintro ⟨p,a⟩
      exact ⟨_,p,a,rfl⟩
    · rintro ⟨_,p,a,_⟩
      exact ⟨p,a⟩

/-! The gaṇa is consulted on the completed stem before ṭāp. The two
ordinal labels instead depend on the actual resulting feminine. -/

def named (h : Head) := PronounScope.byGana ⟨[h.key],.direct⟩

theorem designation (h : Head) : named h = true ↔ h = .universal := by
  rw [named,PronounScope.exactSarvadi.iff_spec,PronounScope.memberEnd]
  simp only [← List.getLast?_eq_some_iff,List.getLast?_singleton,Option.some.injEq]
  simp
  cases h <;> decide

def kind (h : Head) : VowelStrength.Lexeme :=
  let w := Derivation.Feminine.stem h.front .tap
  if w = "dvitīyā" then .dvitIyaF else if w = "tṛtīyā" then .trtIyaF else .other

theorem ord (h : Head) :
    kind h = .dvitIyaF ∨ kind h = .trtIyaF ↔ h = .second ∨ h = .third := by
  rw [kind,Derivation.Feminine.stem_eq]
  cases h <;> decide

open VowelStrength

def plain : Edit := prepose .yat
def pair : Edit := shortenAndAugment

def site (h : Head) (s : Suffix) (e : Edit) : Query :=
  {DesireName.tapSite s e with lexeme := kind h, sarvanaman := named h}

/-- Before priority, the general edit is available throughout. For
7.3.115 the non-pronominal status matters even for the derivative of dvi. -/
-- connects: Panini.Certified.PronounScope | Panini.Certified.VowelStrength | grants | Only the designated simple member has the compulsory paired edit. Its two competitors are tested against the identical ending and stem.
theorem grants (h : Head) (s : Suffix) (e : Edit) :
    (augmentAp (site h s e) = true ↔ e = plain) ∧
    (pronoun (site h s e) = true ↔ h = .universal ∧ e = pair) ∧
    (ordinals (site h s e) = true ↔
      (h = .second ∨ h = .third) ∧ (e = pair ∨ e = plain)) := by
  have ng : Bases.ngit (.sup s.index) = true :=
    (Bases.ngit_iff _).mpr (ObliqueGrade.marked s)
  have sup : Sup (site h s e).ending := by
    cases s <;> simp [Sup,site,DesireName.tapSite]
  have marked : NgitSup (site h s e) :=
    ⟨sup,by simp [site,DesireName.tapSite,ng]⟩
  have ap : Ap (site h s e) := ⟨rfl,rfl⟩
  have optional (z : Edit) : Optionally (site h s e) z ↔ e = z := by
    simp [Optionally,site,DesireName.tapSite]
  have n : named h = false ↔ h ≠ .universal := by
    rw [Ne,← designation]
    cases named h <;> simp
  rw [exactApAugment.iff_spec,exactPronoun.iff_spec,exactOrdinals.iff_spec]
  simp only [augmentApSpec,pronounSpec,ordinalsSpec,marked,ap,optional,true_and]
  change (e = plain ↔ e = plain) ∧
    (named h = true ∧ e = pair ↔ _) ∧
    (named h = false ∧ (kind h = .dvitIyaF ∨ kind h = .trtIyaF) ∧
      (e = pair ∨ e = plain) ↔ _)
  rw [designation,n,ord]
  cases h <;> simp

def permitted (h : Head) (s : Suffix) (e : Edit) :=
  if pronoun (site h s pair) then pronoun (site h s e)
  else if ordinals (site h s pair) then ordinals (site h s e)
  else augmentAp (site h s e)

def Policy (h : Head) (e : Edit) :=
  (h ≠ .bed ∧ e = pair) ∨ (h ≠ .universal ∧ e = plain)

theorem priority (h : Head) (s : Suffix) (e : Edit) :
    permitted h s e = true ↔ Policy h e := by
  unfold permitted
  have g := grants h s pair
  have j := grants h s e
  cases h <;> simp [Policy,g.2.1,g.2.2,j.1,j.2.1,j.2.2]

/-- Even an arbitrary proposed edit must change both components
together. The optional rule cannot create a hybrid. -/
theorem linked (h : Head) (s : Suffix) (e : Edit) (a : permitted h s e = true) :
    e.stemLast = some .a ↔ e.beforeSuffix = some .syat := by
  rcases (priority h s e).mp a with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

/-- The short replacement and the sy of syāṭ precede a common vowel
contact. The ām substitute uses the original āp environment. -/
def changed (h : Head) (s : Suffix) (e : Edit) : Option String := do
  let some .a := e.stemLast | none
  let some .syat := e.beforeSuffix | none
  let b := h.front ++ "a" ++ "sy"
  if locAm (DesireName.tapSite s (replace .amLong)) then
    guard (Sandhi.homogeneous ⟨Sandhi.aa,Sandhi.aa,true,[Sandhi.aa]⟩)
    return b ++ "ām"
  else
    guard (Sandhi.elevated ⟨Sandhi.aa,.ordinary s.body,true,[Sandhi.basic .ai]⟩)
    return b ++ "ai"

def pairedEnd : Suffix → String
  | .nge => "asyai"
  | .ngi => "asyām"

-- connects: Panini.Whole.DesireName | Panini.Certified.Sandhi | changed_eq | With the shortening selected, the long vowel of the augment encounters either residual e or the substitute ām.
theorem changed_eq (h : Head) (s : Suffix) :
    changed h s pair = some (h.front ++ pairedEnd s) := by
  have l := (DesireName.edits s).2
  have v : Sandhi.elevated
      ⟨Sandhi.aa,Sandhi.basic .e,true,[Sandhi.basic .ai]⟩ = true := by
    rw [Sandhi.exactVrddhi.iff_spec]
    exact ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.e,rfl,by decide⟩
  have m : Sandhi.homogeneous ⟨Sandhi.aa,Sandhi.aa,true,[Sandhi.aa]⟩ = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  unfold Sandhi.basic at v
  cases s <;> simp [changed,pair,shortenAndAugment,prepose,l,m,v,guard,
    ObliqueGrade.Suffix.body,Sandhi.basic,pairedEnd,String.append_assoc]

def pool : Cell → List Edit
  | .single _ => [pair,plain]
  | .two => [change .e]

def realize (p : Port) (e : Edit) : Option String :=
  match p.cell with
  | .two => Striya.realize p.head.front.data p.cell.tag
  | .single s =>
    if permitted p.head s e then
      if e = plain then DesireName.apWord p.head.front s else changed p.head s e
    else none

def finish (p : Port) :=
  (pool p.cell).filterMap fun e => (realize p e).map fun w => (e,w)

def Final (p : Port) (e : Edit) (w : String) :=
  match p.cell with
  | .single s =>
    (p.head ≠ .bed ∧ e = pair ∧ w = p.head.front ++ pairedEnd s) ∨
    (p.head ≠ .universal ∧ e = plain ∧ w = p.head.front ++ DesireName.apEnd s)
  | .two => e = change .e ∧ w = p.head.front ++ "ayoḥ"

theorem dual (h : Head) :
    Striya.realize h.front.data Cell.two.tag = some (h.front ++ "ayoḥ") := by
  have a := Striya.realized h.front.data .locative
  exact a

theorem separate : pair ≠ plain := by decide

-- connects: Panini.Whole.StriyaSurface | Panini.Whole.DesireName | finished | The dual os bypasses the special augment choice and its two singular junctions.
theorem finished (p : Port) (e : Edit) (w : String) :
    (e,w) ∈ finish p ↔ Final p e w := by
  simp only [finish,List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq]
  have eqv : (∃ a ∈ pool p.cell, ∃ b, realize p a = some b ∧ a = e ∧ b = w) ↔
      e ∈ pool p.cell ∧ realize p e = some w := by
    constructor
    · rintro ⟨_,k,_,b,rfl,rfl⟩
      exact ⟨k,b⟩
    · exact fun ⟨k,b⟩ => ⟨e,k,w,b,rfl,rfl⟩
  rw [eqv]
  rcases p with ⟨h,c⟩
  cases c with
  | two => simp [pool,realize,Final,dual,eq_comm]
  | single s =>
    have a : permitted h s pair = true ↔ h ≠ .bed := by simp [priority,Policy,separate]
    have b : permitted h s plain = true ↔ h ≠ .universal := by
      simp [priority,Policy,Ne.symm separate]
    simp only [pool,List.mem_cons,List.not_mem_nil,or_false,Final,realize]
    by_cases u : e = pair
    · subst e
      simp [a,changed_eq,separate,eq_comm (a := w)]
    · by_cases t : e = plain
      · subst e
        simp [u,b,DesireName.ap_word,eq_comm (a := w)]
      · simp [u,t]

def last : Pass Port Edit String where
  accepts _ := True
  allows := Final
  run := finish
  checked := finished
  progress p := by
    refine iff_of_true trivial ?_
    rcases p with ⟨h,c⟩
    cases c with
    | two => exact ⟨_,_,rfl,rfl⟩
    | single s =>
      by_cases k : h = .bed
      · exact ⟨_,_,.inr ⟨by simp [k],rfl,rfl⟩⟩
      · exact ⟨_,_,.inl ⟨k,rfl,rfl⟩⟩

theorem safe : first.Feeds last := fun _ _ _ _ => trivial

def grammar := first.chain last safe

theorem continues {i u p} (a : prepare i = some (u,p)) :
    ∃ e w, ((u,p,e),w) ∈ grammar.run i :=
  first.continues last safe ((first.checked i u p).mpr ((prepared i u p).mp a))

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

theorem histories (i : Input) (u : String) (p : Port) (e : Edit) (w : String) :
    ((u,p,e),w) ∈ grammar.run i ↔
    (Admitted i p ∧ u = p.cell.tag) ∧ Final p e w :=
  grammar.checked i (u,p,e) w

/-- Independent spelling relation. No augment choice, executable
candidate list or spelling test occurs in the source conditions. -/
def Reading (h : Head) (c : Cell) (w : String) : Prop :=
  match c with
  | .single s => (h ≠ .bed ∧ w = h.front ++ pairedEnd s) ∨
      (h ≠ .universal ∧ w = h.front ++ DesireName.apEnd s)
  | .two => w = h.front ++ "ayoḥ"

def Surface (i : Input) (w : String) := ∃ p, Admitted i p ∧ Reading p.head p.cell w

theorem readback (p : Port) (w : String) :
    (∃ e, Final p e w) ↔ Reading p.head p.cell w := by
  rcases p with ⟨h,c⟩
  cases c <;> simp [Final,Reading,exists_or,and_assoc]

-- connects: Panini.Whole.Appetite | Panini.Certified.VowelStrength | sound_complete | Count completion licenses precisely the two alternating feminine ordinals. A second outer referent removes both singular augment paths.
theorem sound_complete (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Surface i w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨_,p,e⟩,⟨a,_⟩,k⟩
    exact ⟨p,a,(readback p w).mp ⟨e,k⟩⟩
  · rintro ⟨p,a,k⟩
    obtain ⟨e,b⟩ := (readback p w).mpr k
    exact ⟨(p.cell.tag,p,e),⟨a,rfl⟩,b⟩

/-- All functions are total. One optional admission, followed by one
filterMap on at most two complete edits. There is no repeated rewriting. -/
theorem bounded (i : Input) : (grammar.run i).length ≤ 2 := by
  have b (p : Port) : (finish p).length ≤ 2 := by
    apply Nat.le_trans (List.length_filterMap_le ..)
    cases p.cell <;> simp [pool]
  cases a : prepare i with
  | none => simp [grammar,Pass.chain,first,a]
  | some v =>
    rcases v with ⟨u,p⟩
    simpa [grammar,Pass.chain,first,last,a] using b p

def order (w : String) (r : Case) (n : Nat) : Input :=
  ⟨.ranked w .gen .completesCount,r,n,.feminine⟩

theorem examples :
    grammar.outputs (order "dvi" .dat 1) = ["dvitīyasyai","dvitīyāyai"] ∧
    grammar.outputs (order "tri" .dat 1) = ["tṛtīyasyai","tṛtīyāyai"] ∧
    grammar.outputs ⟨.simple "khaṭva",.dat,1,.feminine⟩ = ["khaṭvāyai"] ∧
    grammar.outputs ⟨.simple "viśva",.dat,1,.feminine⟩ = ["viśvasyai"] := by decide

theorem predictions :
    grammar.outputs (order "tri" .loc 1) = ["tṛtīyasyām","tṛtīyāyām"] ∧
    grammar.outputs (order "tri" .loc 2) = ["tṛtīyayoḥ"] ∧
    grammar.outputs (order "dvi" .loc 2) = ["dvitīyayoḥ"] := by decide

theorem controls :
    grammar.outputs ⟨.ranked "dvi" .dat .completesCount,.dat,1,.feminine⟩ = [] ∧
    grammar.outputs ⟨.simple "dvitīya",.dat,1,.feminine⟩ = [] ∧
    grammar.outputs (order "tri" .gen 2) = [] ∧
    grammar.outputs (order "tri" .loc 0) = [] ∧
    "viśvāyai" ∉ grammar.outputs ⟨.simple "viśva",.dat,1,.feminine⟩ ∧
    "khaṭvasyai" ∉ grammar.outputs ⟨.simple "khaṭva",.dat,1,.feminine⟩ ∧
    "dvitīyāsyai" ∉ grammar.outputs (order "dvi" .dat 1) := by decide

end Panini.Whole.CallGrade
