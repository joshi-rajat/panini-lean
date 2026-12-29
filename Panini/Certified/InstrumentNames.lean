import Panini.Certified.CompoundGender
import Panini.Batch.B054

/-!
# Instrument and locus names, 3.3

We distinguish the formal affixes gha and ghañ. The second has the
additional marker for grade and accent. A local output is either an
affix, or, for an explicitly stipulated form, a stem together with
the affix. Later inflection is separate. Masculine, the semantic role
and the name status concern the whole proposed derivation. For the
general rule of 121 we give the prescription before the special lists.
We do not assume a general characterization of prāyeṇa in 118.
-/
namespace Panini.Certified.InstrumentNames
open Batch.B054 (Site Topic Role Gender Affix)
open CompoundGender (Query check check_iff)

structure Frame where
  site : Site
  gender : Gender
  naming : Bool
  topic : Topic

def il (x : Frame) :=
  x.gender == .masculine && [Role.instrument,.locus].contains x.site.role

def IL (x : Frame) :=
  x.gender = .masculine ∧ (x.site.role = .instrument ∨ x.site.role = .locus)

theorem il_iff (x : Frame) : il x = true ↔ IL x := by
  simp [il,IL]

def exampleFrame (pre root : String) (r : Role) (topic := Topic.other)
    (name := true) : Frame :=
  ⟨⟨pre,root,r⟩,.masculine,name,topic⟩

/-! The seven specified words are supplemented by kaṣa and nikaṣa
through ca as interpreted by the Kāśikā. For touchstones the paraphrase
identifies the surface on which a substance is tested. Compare
[kaṣaty asmin](https://jainqq.org/explore/008414/247) for kaṣa and
[nikaṣyate 'tra](https://kosha.sanskrit.today/word/sa/%E0%A4%A8%E0%A4%BF%E0%A4%95%E0%A4%B7)
for nikaṣa under 3.3.119. The role in the linguistic analysis can
differ from the fact that a touchstone is a tool for a goldsmith.
The members are pre-junction lexical identifiers. No prior substitution
of vī for aj is made in the stipulated result.
-/
structure Item where
  key : Site
  stem : String

def prescribed (items : List Item) (suffix : Affix) (x : Frame) :=
  if il x && x.naming then
    (items.filter (fun e => e.key == x.site)).map fun e => (suffix,e.stem)
  else []

abbrev NameTest := Query Frame (Affix × String)

def At (q : NameTest) (key : Site) (out : String) :=
  q.site.site = key ∧ q.out.2 = out

theorem prescribed_iff (items : List Item) (s : Affix) (q : NameTest) :
    check (prescribed items s) q = true ↔
    IL q.site ∧ q.site.naming = true ∧ q.out.1 = s ∧
    ∃ it ∈ items, At q it.key it.stem := by
  simp only [check_iff,prescribed,List.mem_ite_nil_right,Bool.and_eq_true,il_iff,
    List.mem_map,List.mem_filter,beq_iff_eq,At]
  constructor
  · rintro ⟨⟨hi,hn⟩,x,⟨hm,hk⟩,he⟩
    exact ⟨hi,hn,congrArg Prod.fst he.symm,x,hm,hk.symm,congrArg Prod.snd he.symm⟩
  · rintro ⟨hi,hn,hs,x,hm,hk,he⟩
    exact ⟨⟨hi,hn⟩,x,⟨hm,hk.symm⟩,Prod.ext hs.symm he.symm⟩

def pasture : List Item :=
  [⟨⟨"go","car",.locus⟩,"gocara"⟩,⟨⟨"sam","car",.instrument⟩,"saṃcara"⟩,
   ⟨⟨"","vah",.instrument⟩,"vaha"⟩,⟨⟨"","vraj",.instrument⟩,"vraja"⟩,
   ⟨⟨"vi","aj",.instrument⟩,"vyaja"⟩,⟨⟨"ā","paṇ",.locus⟩,"āpaṇa"⟩,
   ⟨⟨"ni","gam",.locus⟩,"nigama"⟩,⟨⟨"","kaṣ",.locus⟩,"kaṣa"⟩,
   ⟨⟨"ni","kaṣ",.locus⟩,"nikaṣa"⟩]

def Pasture (q : NameTest) :=
  IL q.site ∧ q.site.naming = true ∧ q.out.1 = .gha ∧
   (At q ⟨"go","car",.locus⟩ "gocara" ∨ At q ⟨"sam","car",.instrument⟩ "saṃcara" ∨
    At q ⟨"","vah",.instrument⟩ "vaha" ∨ At q ⟨"","vraj",.instrument⟩ "vraja" ∨
    At q ⟨"vi","aj",.instrument⟩ "vyaja" ∨ At q ⟨"ā","paṇ",.locus⟩ "āpaṇa" ∨
    At q ⟨"ni","gam",.locus⟩ "nigama" ∨ At q ⟨"","kaṣ",.locus⟩ "kaṣa" ∨
    At q ⟨"ni","kaṣ",.locus⟩ "nikaṣa")

-- coverage: 3.3.119 | exactPasture | Stipulate seven gha stems including vyaja, plus kaṣa and nikaṣa, on their respective instrument and locus readings.
-- reading: 3.3.119 | exactPasture | Kāśikā and Nyāsa taking the nine named masculine readings with gha despite 121. Local stems precede nominal endings. | Preverb or first word, lexical root, role in the paraphrase, name status, gender and proposed affix and stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.119.htm
theorem exactPasture : RuleExact "3.3.119" (check (prescribed pasture .gha)) Pasture := by
  refine ⟨?_,⟨⟨exampleFrame "vi" "aj" .instrument,(.gha,"vyaja")⟩,rfl⟩,
    ⟨⟨exampleFrame "go" "car" .instrument,(.gha,"gocara")⟩,rfl⟩⟩
  intro q
  simp [prescribed_iff,pasture,Pasture]

theorem touchstone :
    prescribed pasture .gha (exampleFrame "ni" "kaṣ" .locus) = [(.gha,"nikaṣa")] ∧
    prescribed pasture .gha (exampleFrame "" "kaṣ" .locus) = [(.gha,"kaṣa")] ∧
    prescribed pasture .gha (exampleFrame "ni" "kaṣ" .instrument) = [] := by decide

/-! Take the Tattvabodhinī prescription as stated, with the three
inherited restrictions on meaning, gender and naming. The Kāśikā also
allows some non-names under prāyeṇa. Its illustration with a river
does not specify all such uses. This reading makes no attempt to infer
that distribution from one example. -/
def ford (x : Frame) :=
  if il x && x.site.ava && x.naming then [Affix.ghan] else []

def Ford (q : Query Frame Affix) :=
  IL q.site ∧ q.site.site.left = "ava" ∧
  (q.site.site.root = "tṝ" ∨ q.site.site.root = "stṝ") ∧
  q.site.naming = true ∧ q.out = .ghan

-- coverage: 3.3.120 | exactFord | Select ghañ after ava and either tṝ or stṝ in masculine names of an instrument or a locus.
-- reading: 3.3.120 | exactFord | Tattvabodhinī 1574 and the strict naming reading in the AVG vṛtti. A different reading extends this outside names under prāyeṇa. | Root, preceding member, role, gender, name use and proposed affix. | https://avg-sanskrit.org/sutras/3-3-120.html
theorem exactFord : RuleExact "3.3.120" (check ford) Ford := by
  refine ⟨?_,⟨⟨exampleFrame "ava" "tṝ" .locus,.ghan⟩,rfl⟩,
    ⟨⟨exampleFrame "ava" "tṝ" .locus .riverFord false,.ghan⟩,rfl⟩⟩
  intro q
  simp [check_iff,ford,Ford,List.mem_ite_nil_right,il_iff,Site.ava,and_assoc]

theorem spreading :
    ford (exampleFrame "ava" "stṝ" .instrument) = [.ghan] ∧
    ford (exampleFrame "upa" "stṝ" .instrument) = [] := by decide

def consonant (x : Frame) :=
  if il x && x.naming && x.site.hal then [Affix.ghan] else []

def Hal (s : Site) :=
  ∃ left c, s.root.toList = left ++ [c] ∧ c ∈ "kgṅcjñṭḍṇtdnpbmyrlvśṣsh".toList

theorem hal_correct (s : Site) : s.hal = true ↔ Hal s := by
  unfold Site.hal Hal
  cases e : s.root.toList.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at e
    rw [e]
    simp
  | some x =>
    simp only [List.contains_iff_mem]
    constructor
    · intro h
      have ex := List.getLast?_eq_some_iff.mp e
      obtain ⟨ys,hy⟩ := ex
      exact ⟨ys,x,hy,h⟩
    · rintro ⟨ys,c,h,hc⟩
      rw [h,List.getLast?_concat] at e
      exact (Option.some.inj e) ▸ hc

-- coverage: 3.3.121 | exactConsonant | Propose ghañ on any consonant-final root in a masculine name for an instrument or locus.
-- reading: 3.3.121 | exactConsonant | Kāśikā retains all three restrictions. Local proposal before priority of the specific lists and the water prohibition. | Canonical IAST root before sound changes, gender, naming status, semantic role and proposed affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.121.htm
theorem exactConsonant : RuleExact "3.3.121" (check consonant)
    (fun q => IL q.site ∧ q.site.naming = true ∧ Hal q.site.site ∧ q.out = .ghan) := by
  refine ⟨?_,⟨⟨exampleFrame "" "likh" .instrument,.ghan⟩,by decide⟩,
    ⟨⟨exampleFrame "" "likh" .object,.ghan⟩,rfl⟩⟩
  intro q
  simp [check_iff,consonant,List.mem_ite_nil_right,il_iff,hal_correct,and_assoc]

/-- A prohibition is a positive instruction to withhold the indicated
affix. Here the rival gha would reproduce the very same udaṅká shape
with the same accent. Both possibilities are vetoed for water. The
independent use of lyuṭ is therefore left available. -/
inductive Effect where
  | stipulate (stem : String) (suffix : Affix)
  | preclude (suffix : Affix)
  deriving DecidableEq

def liftLiquid (x : Frame) :=
  if il x && x.naming && x.site.left == "ud" && x.site.root == "añc" then
    if Batch.B054.blocked x.site x.topic then
      [Effect.preclude .gha,.preclude .ghan]
    else [.stipulate "udaṅka" .ghan]
  else []

def WaterExclusion (q : Query Frame Effect) :=
  IL q.site ∧ q.site.naming = true ∧ q.site.site.left = "ud" ∧ q.site.site.root = "añc" ∧
    ((q.site.topic = .water ∧ (q.out = .preclude .gha ∨ q.out = .preclude .ghan)) ∨
     (q.site.topic ≠ .water ∧ q.out = .stipulate "udaṅka" .ghan))

-- coverage: 3.3.123 | exactWater | With ud and añc stipulate udaṅka in ghañ outside water and block both ghañ and gha for water.
-- reading: 3.3.123 | exactWater | Kāśikā on the prohibition with the Nyāsa on indistinguishability of the two stems and accents. The alternative lyuṭ comes from 117. | Masculine instrument or locus analysis, name status, preceding member, root, thing lifted and proposed instruction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.123.htm
theorem exactWater : RuleExact "3.3.123" (check liftLiquid) WaterExclusion := by
  refine ⟨?_,⟨⟨exampleFrame "ud" "añc" .instrument .water,.preclude .gha⟩,rfl⟩,
    ⟨⟨exampleFrame "ud" "añc" .instrument .water,.stipulate "udaṅka" .ghan⟩,rfl⟩⟩
  intro q
  by_cases h : q.site.site.left = "ud" <;> by_cases hr : q.site.site.root = "añc" <;>
    by_cases hw : q.site.topic = .water <;>
    simp [check_iff,liftLiquid,WaterExclusion,Batch.B054.blocked,il_iff,
      h,hr,hw,List.mem_ite_nil_right,and_assoc]

/-! The two primary options for khan are both included. In the
Nyāsa's reading ca also collects four supplementary suffixes.
The separate inference about other roots from the choice of a gh
marker is not a statement about the options on khan. Carry
saṃjñāyām as in the [Pravacanam](https://jainqq.org/pagetext/Paniniya_Ashtadhyayi_Pravachanam_Part_02/003297/409).
Compare the Tattvabodhinī here on the previous masculine name rule. -/
def dig (x : Frame) :=
  if il x && x.naming && x.site.root == "khan"
  then ["gha","ghañ"] ++ ["ḍa","ḍara","ika","ikavaka"] else []

def Dig (q : Query Frame String) :=
  IL q.site ∧ q.site.naming = true ∧ q.site.site.root = "khan" ∧
    (q.out = "gha" ∨ q.out = "ghañ" ∨ q.out = "ḍa" ∨ q.out = "ḍara" ∨
     q.out = "ika" ∨ q.out = "ikavaka")

-- coverage: 3.3.125 | exactDig | Give gha and ghañ plus the four supplementary suffixes for khan in a masculine name for an instrument or locus.
-- reading: 3.3.125 | exactDig | Kāśikā on khan and Nyāsa collecting the additional suffixes with ca. Carry saṃjñāyām under the Pravacanam reading without imposing the prefix of the examples. | Root, name use, gender, semantic role and proposed technical suffix before phonological realization. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm
theorem exactDig : RuleExact "3.3.125" (check dig) Dig := by
  refine ⟨?_,⟨⟨exampleFrame "ā" "khan" .locus,"ikavaka"⟩,rfl⟩,
    ⟨⟨exampleFrame "ā" "khan" .agent,"ikavaka"⟩,rfl⟩⟩
  intro q
  simp [check_iff,dig,Dig,il_iff,List.mem_ite_nil_right,and_assoc]

theorem unnamed (p : String) (r : Role) (t : Topic) :
    dig (exampleFrame p "khan" r t false) = [] := by
  simp [dig,exampleFrame]

end Panini.Certified.InstrumentNames
