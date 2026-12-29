import Std

/-!
# Stem alternations at the suffix boundary, 6.4.40–59

The input is an already segmented formation. Lists of SLP1 characters
represent sounds (e.g. A = ā, K = kh, B = bh, S = ś, z = ṣ). Each output
is the list of alternatives for the **left** side of the boundary. The
affix is retained as context. Examples which attach a tail say so explicitly.
Order in the list does not encode preference. Unchanged means no change
in this fragment. There is no decision about which affixes a root licenses.

Sources
* Pāṭha, ashtadhyayi-com/data, revision 1ad4bfdf, 6.4.40–59.
* Kāśikāvṛtti ad 6.4.40–59, including the controls for 43–44, 49–52, 57–58
  https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/चतुर्थः_पादः
* Nyāsa ad 6.4.42, 47, 53, 56, 57 in the Sanskrit Documents edition, e.g.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.56.htm
* Katre on the listed suffixes at https://sanskritdictionary.com/panini/6-4-55
* Nyāsa on the end of the chandas restriction and the unmarked roots kṣi
  https://sanskritvidya.com/panini/6/4/59

The models do not compute accent, augment eligibility, reduplication,
general asiddhatva, or later saṃhitā operations. The one normalization
used below is a + ā → ā at the nasal replacement site.
-/

namespace Panini.Batch.B153

abbrev Form := List Char

def showWith (xs : List Form) (tail : String) : List String :=
  xs.map fun x => String.mk (x ++ tail.toList)

/-! ## 6.4.40–45

The roots sampled here all end in a short a followed by n or m.
The spelling separates that final nasal from the rest. The special
extensions of 40 to other roots and to ū are outside the model.
-/

inductive NasalRoot where
  | jan | san | khan | tan | kram | gam
  deriving DecidableEq

def NasalRoot.onset : NasalRoot → Form
  | .jan => ['j']
  | .san => ['s']
  | .khan => ['K']
  | .tan => ['t']
  | .kram => ['k', 'r']
  | .gam => ['g']

def NasalRoot.lastSound : NasalRoot → Char
  | .gam | .kram => 'm'
  | _ => 'n'

def NasalRoot.bare (r : NasalRoot) : Form := r.onset ++ ['a', r.lastSound]

def NasalRoot.trio : NasalRoot → Bool
  | .jan | .san | .khan => true
  | _ => false

inductive NasalAffix where
  | kvip | vit | vanip | kta | ktavatu | ktin | ktic | san (it : Bool)
  | yak | yang | trc
  deriving DecidableEq

/-- The onset after markers are removed and any iṭ is supplied. For
kvip and viṭ the nasal operations use the affix identity directly. -/
def NasalAffix.initial : NasalAffix → Option Char
  | .kvip | .vit => none
  | .vanip => some 'v'
  | .san true => some 'i'
  | .san false => some 's'
  | .yak | .yang => some 'y'
  | _ => some 't'

def NasalAffix.kitOrNgit : NasalAffix → Bool
  | .kvip | .kta | .ktavatu | .ktin | .ktic | .yak | .yang => true
  | _ => false

/-- Only s and t from jhal occur as initial sounds in the sample.
The san + ktic exception has priority over the jhal branch. -/
def nasal (r : NasalRoot) (s : NasalAffix) : List Form :=
  let dropped := r.onset ++ ['a']
  let long := r.onset ++ ['A']
  let jhal := s.initial == some 't' || s.initial == some 's'
  if r == .gam && s == .kvip then [dropped]
  else if s == .vit || s == .vanip then [long]
  else if r == .san && s == .ktic then [long, r.bare, dropped]
  else if r.trio && jhal && (s.kitOrNgit || s == .san false) then [long]
  else if (r.trio && s.initial == some 'y' && s.kitOrNgit) ||
          (r == .tan && s == .yak) then [long, r.bare]
  else [r.bare]

-- coverage: 6.4.40 | gam_kvip | The m of gam disappears before kvip without lengthening, unlike viṭ, prior to tuk.
theorem gam_kvip :
    nasal .gam .kvip = [['g','a']] ∧ nasal .gam .vit = [['g','A']] :=
  ⟨rfl, rfl⟩

-- coverage: 6.4.41 | nasal_before_v | For sampled am and an finals, viṭ and vanip give the same contracted long vowel at the nasal site.
theorem nasal_before_v (r : NasalRoot) :
    nasal r .vit = [r.onset ++ ['A']] ∧
    nasal r .vanip = [r.onset ++ ['A']] := by
  cases r <;> exact ⟨rfl, rfl⟩

-- coverage: 6.4.42 | jhal_and_augment | Jan, san and khan lengthen before kta, ktavatu and ktin, but iṭ blocks the jhal condition on san.
theorem jhal_and_augment (r : NasalRoot) (h : r.trio = true) :
    nasal r .kta = [r.onset ++ ['A']] ∧
    nasal r .ktavatu = [r.onset ++ ['A']] ∧
    nasal r .ktin = [r.onset ++ ['A']] ∧
    nasal r (.san true) = [r.bare] ∧
    nasal r .trc = [r.bare] := by
  cases r <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | contradiction

theorem san_before_san :
    nasal .san (.san false) = [['s','A']] ∧
    nasal .san (.san true) = [['s','a','n']] := ⟨rfl, rfl⟩

-- coverage: 6.4.43 | trio_y_options | Yak and yaṅ give two alternatives for each of jan, san and khan. Śyan is excluded.
theorem trio_y_options (r : NasalRoot) (h : r.trio = true) :
    nasal r .yak = [r.onset ++ ['A'], r.bare] ∧
    nasal r .yang = nasal r .yak := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | contradiction

-- coverage: 6.4.44 | tan_yak_only | Tan before yak admits both tā and tan, while yaṅ leaves the local stem alone.
theorem tan_yak_only :
    showWith (nasal .tan .yak) "yate" = ["tAyate", "tanyate"] ∧
    nasal .tan .yang = [NasalRoot.tan.bare] := by decide

-- coverage: 6.4.45 | san_ktic_three | Ktic permits replacement, retention and loss of n in san, unlike ktin.
theorem san_ktic_three :
    showWith (nasal .san .ktic) "tiH" = ["sAtiH", "santiH", "satiH"] ∧
    showWith (nasal .san .ktin) "tiH" = ["sAtiH"] := by decide

/-! ## 6.4.46–59

The following suffix inventory includes two controls outside the scope
of 46, namely tiP (sārvadhātuka) and tva (nominal). The Boolean attached
to certain suffixes records the actual presence of iṭ, not the mere
possibility of taking it. Only the segment under study is rewritten.
-/

inductive Ending where
  | trc (it : Bool) | tumun (it : Bool) | tavya | nvul | nic
  | kta (it : Bool) | ktavatu (it : Bool)
  | am | anta | alu | ayya | itnu | isnu | lyap
  | tip | tva
  deriving DecidableEq

def Ending.ardha : Ending → Bool
  | .tip | .tva => false
  | _ => true

structure Usage where
  mantra : Bool := false
  sacrifice : Bool := false
  chandas : Bool := false

def hal (c : Char) : Bool := "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c

def finalHal (b : Form) : Bool :=
  match b.reverse with
  | c :: _ => hal c
  | [] => false

/-- At the introduction of the suffix. There is no iterative deletion
of vowels that only come to stand at the end after this operation. -/
def loseA (b : Form) : Form :=
  match b.reverse with
  | 'a' :: cs => cs.reverse
  | _ => b

inductive YaSource where
  | yang | kyac | kyang

/-- Split out the *affix* ya, keeping lexical y in the unanalysed
part of the stem. Short final a is lost even when y is retained. -/
def yaForms (b : Form) (src : YaSource) : List Form :=
  let retained := loseA (b ++ ['y', 'a'])
  if finalHal b then
    match src with
    | .yang => [b]
    | .kyac | .kyang => [b, retained]
  else [retained]

/-- Lexical identity matters even for two bases with the same current
sounds, as illustrated by āp and the substitute of iṅ in 57. A regular
base is supplied after any prior shortening or deletion. -/
inductive NiBase where
  | jan | sham | ap | ing | regular (b : Form)

def NiBase.sounds : NiBase → Form
  | .jan => ['j','a','n']
  | .sham => ['S','a','m']
  | .ap | .ing => ['A','p']
  | .regular b => b

def shortVowel (v : Char) : Bool := "aiufx".toList.contains v

/-- The last consonant has to be preceded immediately by a light vowel.
On the sampled VC finals this is exactly a short vowel followed by a
single consonant before ṇi. A cluster and a long vowel both fail. -/
def laghuBeforeLast (b : Form) : Bool :=
  match b.reverse with
  | c :: v :: _ => hal c && shortVowel v
  | _ => false

/-- The possible exponents of ṇi itself. In the retained branch i is
the input to any subsequent operations, e.g. guṇa. The niṣṭhā split
follows the Kāśikā's first reading at 52, with saṃjñapita as its aniṭ
control. The alternative analysis as a timing prescription is omitted. -/
def niParts (b : NiBase) (s : Ending) (u : Usage) : List Form :=
  match s with
  | .am | .anta | .alu | .ayya | .itnu | .isnu => [['a','y']]
  | .lyap =>
    match b with
    | .ap => [['a','y'], []]
    | _ => if laghuBeforeLast b.sounds then [['a','y']] else [[]]
  | .kta it | .ktavatu it => if it then [[]] else [['i']]
  | .trc true =>
    match b with
    | .jan => if u.mantra then [[]] else [['i']]
    | .sham => if u.sacrifice then [[]] else [['i']]
    | _ => [['i']]
  | .trc false | .tumun false | .tavya | .nvul | .nic => [[]]
  | _ => [['i']]

inductive ShortRoot where
  | yu | plu | ksi
  deriving DecidableEq

def ShortRoot.sounds : ShortRoot → Form
  | .yu => ['y','u']
  | .plu => ['p','l','u']
  | .ksi => ['k','z','i']

def lengthen (b : Form) : Form :=
  match b.reverse with
  | 'u' :: cs => cs.reverse ++ ['U']
  | 'i' :: cs => cs.reverse ++ ['I']
  | _ => b

inductive Anga where
  | plain (b : Form)
  | bhrasj
  | ya (base : Form) (src : YaSource)
  | ni (base : NiBase)
  | short (r : ShortRoot)

def Anga.original : Anga → Form
  | .plain b => b
  | .bhrasj => ['B','r','a','s','j']
  | .ya b _ => b ++ ['y','a']
  | .ni b => b.sounds ++ ['i']
  | .short r => r.sounds

/-- For the specified upadeśa remove r and the upadhā s, placing r
after the vowel. The control for kit keeps this branch unavailable
without attempting the separate process of samprasāraṇa. -/
def replaceRam : Form → Form
  | [c, 'r', v, 's', j] => [c, v, 'r', j]
  | b => b

def rewrite (a : Anga) (s : Ending) (u : Usage := {}) : List Form :=
  if s.ardha then
    match a with
    | .plain b => [loseA b]
    | .bhrasj =>
      match s with
      | .trc false | .tumun false | .tavya => [a.original, replaceRam a.original]
      | _ => [a.original]
    | .ya b src => yaForms b src
    | .ni b => (niParts b s u).map fun e => b.sounds ++ e
    | .short r =>
      if s == .lyap && (r == .ksi || u.chandas)
      then [lengthen r.sounds] else [r.sounds]
  else [a.original]

-- coverage: 6.4.46 | outside_ardha | The common domain gate prevents every modeled operation of 47 through 59 before tiP and tva.
theorem outside_ardha (a : Anga) (s : Ending) (u : Usage) (h : s.ardha = false) :
    rewrite a s u = [a.original] := by
  simp [rewrite, h]

-- coverage: 6.4.47 | ram_alternatives | Bhrasj has two positional outcomes before aniṭ tṛc, tumun and tavya, with the ram alternative absent before kta.
theorem ram_alternatives (u : Usage) :
    rewrite .bhrasj (.trc false) u = ["Brasj".toList, "Barj".toList] ∧
    rewrite .bhrasj (.tumun false) u = rewrite .bhrasj (.trc false) u ∧
    rewrite .bhrasj .tavya u = rewrite .bhrasj (.trc false) u ∧
    rewrite .bhrasj (.kta false) u = ["Brasj".toList] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.48 | a_only | Plain stems lose exactly one short final a before a sampled ārdhadhātuka, with final ā retained.
theorem a_only (b : Form) (s : Ending) (h : s.ardha = true) (u : Usage) :
    rewrite (.plain (b ++ ['a'])) s u = [b] ∧
    rewrite (.plain (b ++ ['A'])) s u = [b ++ ['A']] := by
  simp [rewrite, h, loseA]

theorem lexical_y_kept (b : Form) :
    rewrite (.plain (b ++ ['y'])) (.trc true) = [b ++ ['y']] := by
  simp [rewrite, Ending.ardha, loseA]

-- coverage: 6.4.49 | yang_boundary | Yaṅ loses ya after a consonant and only a after vowels in the sample.
theorem yang_boundary (b : Form) (c : Char) (s : Ending) (h : s.ardha = true) :
    rewrite (.ya (b ++ [c]) .yang) s =
      if hal c then [b ++ [c]] else [b ++ [c,'y']] := by
  cases hc : hal c <;> simp [rewrite, h, yaForms, finalHal, hc, loseA]

-- coverage: 6.4.50 | kya_boundary | Kyac and kyaṅ retain a y option after consonants while a is obligatorily lost.
theorem kya_boundary (b : Form) (c : Char) (hc : hal c = true)
    (s : Ending) (h : s.ardha = true) :
    rewrite (.ya (b ++ [c]) .kyac) s = [b ++ [c], b ++ [c,'y']] ∧
    rewrite (.ya (b ++ [c]) .kyang) s = rewrite (.ya (b ++ [c]) .kyac) s := by
  simp [rewrite, h, yaForms, finalHal, hc, loseA]

theorem ya_controls :
    showWith (rewrite (.ya "beBid".toList .yang) (.trc true)) "itA" = ["beBiditA"] ∧
    showWith (rewrite (.ya "lolU".toList .yang) (.trc true)) "itA" = ["lolUyitA"] ∧
    showWith (rewrite (.ya "samiD".toList .kyac) (.trc true)) "itA" =
      ["samiDitA", "samiDyitA"] ∧
    rewrite (.ya "beBid".toList .yang) .tip = ["beBidya".toList] := by decide

-- coverage: 6.4.51 | ni_augment_contrast | A regular ṇi base loses i before ṇvul and retains it before iṭ-augmented tṛc.
theorem ni_augment_contrast (b : Form) (u : Usage) :
    rewrite (.ni (.regular b)) .nvul u = [b] ∧
    rewrite (.ni (.regular b)) (.trc true) u = [b ++ ['i']] := by
  simp [rewrite, Ending.ardha, niParts, NiBase.sounds]

theorem karaka :
    showWith (rewrite (.ni (.regular "kAr".toList)) .nvul) "akaH" = ["kArakaH"] :=
  by decide

-- coverage: 6.4.52 | nistha_augment | For the Kāśikā's first analysis of kta and ktavatu, set niṣṭhā deletes ṇi while the aniṭ control retains it.
theorem nistha_augment (b : NiBase) (it : Bool) (u : Usage) :
    rewrite (.ni b) (.kta it) u =
      (if it then [b.sounds] else [b.sounds ++ ['i']]) ∧
    rewrite (.ni b) (.ktavatu it) u = rewrite (.ni b) (.kta it) u := by
  cases it <;> simp [rewrite, Ending.ardha, niParts]

theorem nistha_controls :
    showWith (rewrite (.ni (.regular "kAr".toList)) (.kta true)) "itam" = ["kAritam"] ∧
    showWith (rewrite (.ni (.regular "saMjYap".toList)) (.kta false)) "taH" =
      ["saMjYapitaH"] := by decide

-- coverage: 6.4.53 | jan_mantra | Jan before iṭ and tṛc loses ṇi exactly in a mantra, independent of the sacrifice flag.
theorem jan_mantra (u : Usage) :
    rewrite (.ni .jan) (.trc true) u = ["jan".toList] ↔ u.mantra = true := by
  cases u with
  | mk m y v => cases m <;> cases y <;> cases v <;> decide

-- coverage: 6.4.54 | sham_sacrifice | Śam before iṭ and tṛc loses ṇi exactly in the sacrificial use, independent of the mantra flag.
theorem sham_sacrifice (u : Usage) :
    rewrite (.ni .sham) (.trc true) u = ["Sam".toList] ↔ u.sacrifice = true := by
  cases u with
  | mk m y v => cases m <;> cases y <;> cases v <;> decide

/-- The supplied tail includes the augment and the nominative singular
of the agent suffix. No inflection is inferred from the stem. -/
theorem agent_forms :
    showWith (rewrite (.ni .jan) (.trc true) {mantra := true}) "itA" = ["janitA"] ∧
    showWith (rewrite (.ni .sham) (.trc true) {sacrifice := true}) "itA" = ["SamitA"] :=
  by decide

-- coverage: 6.4.55 | six_ay | Each of ām, anta, ālu, āyya, itnu and iṣṇu gives ay instead of the underlying i of ṇi.
theorem six_ay (b : NiBase) (u : Usage) :
    rewrite (.ni b) .am u = [b.sounds ++ ['a','y']] ∧
    rewrite (.ni b) .anta u = rewrite (.ni b) .am u ∧
    rewrite (.ni b) .alu u = rewrite (.ni b) .am u ∧
    rewrite (.ni b) .ayya u = rewrite (.ni b) .am u ∧
    rewrite (.ni b) .itnu u = rewrite (.ni b) .am u ∧
    rewrite (.ni b) .isnu u = rewrite (.ni b) .am u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.56 | laghu_window | Before lyap a regular ṇi base with final VC takes ay when V is short and otherwise drops ṇi.
theorem laghu_window (b : Form) (v c : Char) (hc : hal c = true) (u : Usage) :
    rewrite (.ni (.regular (b ++ [v,c]))) .lyap u =
      (if shortVowel v then [b ++ [v,c,'a','y']] else [b ++ [v,c]]) := by
  cases hv : shortVowel v <;>
    simp [rewrite, Ending.ardha, niParts, NiBase.sounds, laghuBeforeLast, hc, hv]

/-- Nyāsa on 56. The intermediate change of bebhidya before ṇic
exposes the short i followed by d relevant to the next stage.
The two contexts are different. The first is represented by the same
ārdhadhātuka gate used in 49, without supplying a surface form for ṇic. -/
theorem prior_ya_loss :
    (rewrite (.ya "beBid".toList .yang) .nic).flatMap
      (fun b => showWith (rewrite (.ni (.regular b)) .lyap) "ya") =
        ["beBidayya"] ∧
    showWith (rewrite (.ni (.regular "pAt".toList)) .lyap) "ya" = ["pAtya"] :=
  by decide

-- coverage: 6.4.57 | ap_lexical | Lexical āp before ṇi and lyap permits ay or deletion. The homophonous iṅ substitute only permits deletion.
theorem ap_lexical (u : Usage) :
    NiBase.ap.sounds = NiBase.ing.sounds ∧
    rewrite (.ni .ap) .lyap u = ["Apay".toList, "Ap".toList] ∧
    rewrite (.ni .ing) .lyap u = ["Ap".toList] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 6.4.58 | vedic_u | Lyap lengthens u in yu and plu only under chandas. A tṛc control leaves u unchanged.
theorem vedic_u (u : Usage) :
    rewrite (.short .yu) .lyap u = (if u.chandas then [['y','U']] else [['y','u']]) ∧
    rewrite (.short .plu) .lyap u =
      (if u.chandas then [['p','l','U']] else [['p','l','u']]) ∧
    rewrite (.short .plu) (.trc false) u = [['p','l','u']] := by
  cases u with
  | mk m y v => cases v <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.4.59 | ksi_any_register | Unmarked kṣi before lyap lengthens i to ī in both registers, without extending that change to tṛc.
theorem ksi_any_register (u : Usage) :
    rewrite (.short .ksi) .lyap u = [['k','z','I']] ∧
    rewrite (.short .ksi) (.trc true) u = [['k','z','i']] :=
  ⟨rfl, rfl⟩

end Panini.Batch.B153
