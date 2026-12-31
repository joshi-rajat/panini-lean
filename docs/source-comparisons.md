# Twenty checks against Sanskrit sources

Each comparison links one earlier derivation to a new calculation that
tests an additional condition. The cited passage supplies examples
or a reading of the rule. Other forms are predictions of the indicated
model. A rejected form can still occur in a different construction.

Sixteen examples agreed within the tested scope. Four needed
qualifications about the input or about using the result at a later
stage. These are project source checks. They still need independent
review by a Sanskrit grammarian.

## Agreements with qualifications

### Study participles and the numeral flag

[Earlier study](../Panini/Derivation/ParticipleChoice.lean) · [Extended derivation](../Panini/Whole/PresentWitness.lean)

The [Kāśikā on 3.2.130](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.130.htm) contrasts *adhīyan pārāyaṇam* with *kṛcchreṇa adhīte*. The earlier study excludes the nominative discussion in [Kāśikā on 3.2.124](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm), where *adhīyānaḥ* appears beside *adhīte*. The [Dhātuvṛtti entry for iṅ](https://kosha.sanskrit.today/word/sa/%E0%A4%87%E0%A4%99%E0%A5%8D) gives *adhīyatī*. The extension predicts *adhīyānā* on the śānac branch and rejects *adhīyantī*.

[PartNasal](../Panini/Whole/PartNasal.lean) previously set the numeral flag to true for a participle. The old example stopped before the prohibition in [Kāśikā on 4.1.10](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm). The new derivation tests it. The theorem `conflated` shows how treating the verbal label *sat* as the numeral label *ṣaṭ* would wrongly block the feminine ending. Theorem `unblocked` checks the corrected input.

### The impaired part and its bearer

[Earlier study](../Panini/Derivation/DativeContrasts.lean) · [Extended derivation](../Panini/Whole/DativeWitness.lean)

The second and third examples under *yenāṅgavikāraḥ* in the [Kāśikā on 2.3.20](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/) give *pādena khañjaḥ* and *pāṇinā kuṇṭhaḥ*. The earlier `linked_obliques` agrees on *pādena*. Its short-*a* inflector excludes *pāṇi*. The extension reaches *pāṇinā* via [Kāśikā on 7.3.120](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.120.htm).

The model predicts two possible instrumentals when both analyses point to the same person. Moving the hand to a different person leaves only *pādena*. A defect predicated of the part itself fails this test.

### Forecasts with an assessment of ability

[Earlier study](../Panini/Derivation/FutureSpeech.lean) · [Extended derivation](../Panini/Whole/ForecastWitness.lean)

The mixed-day example *adya śvo vā bhaviṣyati* after the two *śvas* examples in [Kāśikā on 3.3.15](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.15.htm) supports `alternatives`. The [ḍupacaṣ entry, first paradigm](https://sanskrit.uohyd.ac.in/scl/dhaatupaatha/files/mA646.html) lists *paktā*, *pakṣyate* and *paceta*. The [Kāśikā on 3.3.154–155](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/) illustrates the assessment with *bhuñjīta* and *bhokṣyate*.

For *pac*, the extension predicts *paceta* alongside *pakṣyate* on mixed days or *paktā* on later days. Linking *yad* to that assessment leaves only *paceta*. An unrelated *yad* preserves both options.

### Repeated recitation and voice

[Earlier study](../Panini/Derivation/VoiceBeneficiary.lean) · [Extended derivation](../Panini/Whole/BenefitWitness.lean)

The *abhyāsa* gloss and closing question in the [Kāśikā on 1.3.71](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.71.htm) distinguish repeated *padaṃ mithyā kārayate* from a single *padaṃ mithyā kārayati*. This agrees with `middle_iff` and `active_iff` for action benefiting another. Two reports of the same performance still count once.

Extending the cue analysis in [Nyāsa on 1.3.77](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm), the model predicts *kāraya* or *kārayasva* for a single command with a linked self-benefit cue. Repeated faulty recitation leaves only *kārayasva*.

## Agreements on the tested cases

### The cow and the herder

[Earlier study](../Panini/Derivation/PassiveStems.lean) · [Extended derivation](../Panini/Whole/PassiveWitness.lean)

The final two examples in the [Kāśikā on 3.1.64](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.64.htm) give *anvavāruddha gauḥ svayam eva* and *anvavārodhi gauḥ gopālakena*. The verbs agree with `acting_words` and `passive_words`. The extension derives nominative *gauḥ* in both and instrumental *gopālakena* for the external agent.

For two or more herders the model predicts *gopālakābhyām* and *gopālakaiḥ*. The dual ending admits only the instrumental here. Changing the patient to a tool blocks the self-action reading.

### Present and perfect forms of *vid*

[Earlier study](../Panini/Derivation/PerfectEndings.lean) · [Extended derivation](../Panini/Whole/VidWitness.lean)

The first second-person entry in each list in the [Kāśikā on 3.4.83](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.83.htm) gives *vettha* and *vetsi*. Bālamanoramā there gives *viveditha* immediately after *vividuḥ*. The second singular agrees with `present_tables` and `active_tables`.

For a pre-today event known indirectly, `switch` predicts that linking *sma* to that event changes *viveditha* to the alternatives *vetsi* and *vettha* under [Kāśikā on 3.2.118](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.118.htm). Linking it elsewhere leaves *viveditha* alone.

### Counting recipients of an allocation

[Earlier study](../Panini/Derivation/KrtCases.lean) · [Extended derivation](../Panini/Whole/RecipientWitness.lean)

In the second pair before *bahulagrahaṇaṃ kim*, the [Kāśikā on 2.3.62](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.62.htm) gives *godhā kālakā dārvāghāṭas te vanaspatīnām* and *te vanaspatibhyaḥ*. Both agree with `allocation_exact` in this Vedic context.

The model predicts only the dative in ordinary usage. Moving one recipient to a different event leaves two individuals, so repeated mentions cannot license the plural. The short-vowel form *vanaspatinām* also fails.

### Accent and the two analyses of *jīvase*

[Earlier study](../Panini/Derivation/VedicInfinitives.lean) · [Extended derivation](../Panini/Whole/VedaWitness.lean)

The *ase, asen* entry in the [Kāśikā on 3.4.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.9.htm) gives *kratve dakṣāya jīvase*. Nyāsa assigns both suffixes to *jīvase* and distinguishes their accents. The closing entries give *sūtave*, *kartave* and *hartave*. These readings agree with `parse_iff` and `ambiguity`.

The model predicts *jīváse* for *ase* and *jī́vase* for *asen* under [Kāśikā on 3.1.3](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm) and [Kāśikā on 6.1.197](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm). It rejects *jīvasé*. The 3.4.9 examples do not print the accents.

### Compound order changes the next sound

[Earlier study](../Panini/Derivation/MemberPrecedence.lean) · [Extended derivation](../Panini/Whole/OrderWitness.lean)

The first two examples after optional niṣṭhā placement in the [Kāśikā on 2.2.37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm) are *agnyāhitaḥ* and *āhitāgniḥ*. Both agree with `fire`.

Before *atra*, the extension predicts *agnyāhito ’tra* and *āhitāgniratra*, rejecting *agnyāhitaratra*. The [Kāśikā on 6.1.113](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm) illustrates the underlying contrast with *vṛkṣo ’tra* and *agniratra*.

### Enduring and ordinary agents

[Earlier study](../Panini/Derivation/VowelQuantity.lean) · [Extended derivation](../Panini/Whole/QuantityWitness.lean)

From *kālāntarasthāyī* to *sthire iti kim*, the [Kāśikā on 3.3.17](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.17.htm) gives *candanasāraḥ*, *khadirasāraḥ* and the controls *sartā*, *sārakaḥ*. This agrees with `contrast` for *sṛ*. Nyāsa identifies the genitive compound.

The model predicts *candanasya sāraḥ* or *candanasāraḥ* for an action. Switching only to an ordinary agent leaves *candanasya sārakaḥ* and *candanasya sartā*. The restriction in [Kāśikā on 2.2.16](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.16.htm) blocks compounding here.

### An overt suffix changes the feminine stem

[Earlier study](../Panini/Derivation/MaterialOverrides.lean) · [Extended derivation](../Panini/Whole/MatterWitness.lean)

The penultimate pair in the [Kāśikā on 4.3.156](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.156.htm), *dvisahasraḥ* and *dvisāhasraḥ*, matches `transfer_words`. Compare *dvisahasram* and *dvisāhasram* after *sahasrāt* in [Kāśikā on 5.1.29](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.29.htm).

Following the numeral examples *dviśatā* and *triśatā* under [Kāśikā on 4.1.22](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.22.htm) and the overt suffix rule at [Kāśikā on 4.1.15](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm), the model predicts *dvisahasrā* and *dvisāhasrī*. It rejects *dvisahasrī* and *dvisāhasrā*.

### Two nasal variants in the feminine

[Earlier study](../Panini/Derivation/Habitual.lean) · [Extended derivation](../Panini/Whole/HabitWitness.lean)

The opening duals *māṣavāpiṇau* and *māṣavāpinau* in the [Kāśikā on 8.4.11](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.11.htm) match `repeated_actions`. Nyāsa selects 3.2.81 over 3.2.78 here. The extension recovers *māṣavāpiṇī* and *māṣavāpinī*, both printed after the *gargabhaginī* discussion.

The [Kāśikā on 3.2.81](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.81.htm) gives masculine plurals. The model predicts feminine *kṣīrapāyinī* and *kṣīrapāyiṇī*. A mere disposition in place of repeated action fails the *māṣa* test.

### The two non-reduplicated Vedic verbs

[Earlier study](../Panini/Derivation/AffixSurvival.lean) · [Extended derivation](../Panini/Whole/SignWitness.lean)

Immediately after *juhotyādibhyas tāvan na bhavati*, the [Kāśikā on 2.4.76](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.76.htm) gives *dāti priyāṇi* and *dhāti devam*, matching `spellings`. The new accent analysis agrees with *dā́ti priyā́ṇi* in [Ṛgveda 4.8.3c, p. 7](https://linguistics.berkeley.edu/gholland/rigveda/rvprt/RV04P.pdf#page=7) and *dhiṣáṇā dhāti devám* in [Ṛgveda 7.90.3b, p. 45](https://linguistics.berkeley.edu/gholland/rigveda/rvprt/RV07P.pdf#page=45).

Moving the second verb to the opening of the verse quarter predicts *dhā́ti*. The first example rejects the reduplicated *dadāti*. The second analysis assumes no continuing *yad* relation.

### Worship and the case of the target

[Earlier study](../Panini/Derivation/Denominative.lean) · [Extended derivation](../Panini/Whole/NounVerbWitness.lean)

The first worship example in the [Kāśikā on 3.1.19](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.19.htm) gives *namasyati devān*, agreeing with `kyac_actions`. Nyāsa explains why incorporated *namas* does not govern a dative. The first example in [2.3.16](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.16.htm) has independent *namo devebhyaḥ*.

The model predicts *namasyati devam* and *namasyati devau*. It rejects *namasyati devebhyaḥ* for the same direct target. It leaves the independent head as *namas* before sandhi.

### A silent suffix and the verse boundary

[Earlier study](../Panini/Derivation/ZeroNouns.lean) · [Extended derivation](../Panini/Whole/EmptyWitness.lean)

The [Kāśikā on 3.2.66](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm) gives *agniś ca havyavāhanaḥ* and, after *anantaḥpādam iti kim*, *havyavāḍagnir ajaraḥ pitā naḥ*. Both left-hand forms agree with `vah_split`. Nyāsa’s last sentence restores ṇvi inside the verse quarter.

The extension predicts *havyavāṭ* before *pitā* by [Kāśikā on 8.4.55](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm). It rejects that same devoiced ending before *agni*.

### Human and divine solar names

[Earlier study](../Panini/Derivation/KyapSelection.lean) · [Extended derivation](../Panini/Whole/YaWitness.lean)

The solar clause after *rājasūya* in the [Kāśikā on 3.1.114](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.114.htm) supports *sūryaḥ* from *sṛ* and *sū*, as in `solar_ambiguity`. The closing [Nyāsa on 4.1.48](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.48.htm) distinguishes divine *sūryā* and human *sūrī*.

The extension predicts human accusative dual *sūryau* and divine *sūrye*. Reversing the spouse relation fails. Using ṭāp for cāp would preserve the singular spelling but remove the [c-marked final accent](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm).

### Five pairs of middle aorists

[Earlier study](../Panini/Derivation/AoristOverrides.lean) · [Extended derivation](../Panini/Whole/AoristWitness.lean)

The [Kāśikā on 3.1.61](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/) gives *adīpi, adīpiṣṭa*, *ajani, ajaniṣṭa*, *apūri, apūriṣṭa*, *atāyi, atāyiṣṭa* and *apyāyi, apyāyiṣṭa*. These are pairs 1–2 and 4–6 after the root glosses. The singular outputs agree with `padAndJan`.

The model predicts dual *ajaniṣātām* and plural *ajaniṣata*. It rejects *ajanita* on this route because the intervening *iṭ* is outside the stem. See the discussion of *aṅgād iti kim* in the [Kāśikā on 8.2.27](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/).

### Pitch before *tatra* and *kva*

[Earlier study](../Panini/Derivation/RecitedAccent.lean) · [Extended derivation](../Panini/Whole/PitchWitness.lean)

The [Kāśikā on 8.4.66](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm) gives *gārgyaḥ* and *vātsyaḥ*. The [Kāśikā on 8.4.67](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.67.htm) gives *gārgyas tatra*, *vātsyas tatra*, *gārgyaḥ kva* and *vātsyaḥ kva*. The common reading in `RecitedAccent` blocks dependent svarita on the second vowel before those following accents. Gārgya, Kāśyapa and Gālava retain it.

Using the *tral* alternative under [Kāśikā on 5.3.12](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.12.htm), the model predicts the pitch pattern of *gārgyaḥ kutra*. A break before *kva* restores the fall in the common reading. Consonant spellings are supplied for context.

### Perfect of *veñ* in close contact

[Earlier study](../Panini/Derivation/RootChange.lean) · [Extended derivation](../Panini/Whole/WeaveWitness.lean)

After *ikāra uccāraṇārthaḥ*, the [Kāśikā on 2.4.41](https://sanskritvidya.com/panini/2/4/41) lists *uvāya, ūyatuḥ, ūyuḥ, ūvatuḥ, ūvuḥ, vavau, vavatuḥ, vavuḥ*, agreeing with `paradigms`. The [Kāśikā on 8.3.21](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.21.htm) gives *tantra utam* and *tantrayutam* with *kta* after *pade iti kim*.

The finite predictions include *tantre vavau*, *tantrayuvāya* and *tantra uvāya*. The model rejects *tantrovāya*. Deleting *y* cannot trigger a new guṇa step, as illustrated by *asmā uddhara* in the [Kāśikā on 8.2.1](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.1.htm).

### Wishing for the slaying of an enemy

[Earlier study](../Panini/Derivation/VerbalCompound.lean) · [Extended derivation](../Panini/Whole/SlayWitness.lean)

The [Kāśikā on 3.2.49](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.49.htm) gives *śatruhaḥ* after *timihaḥ* and *śatrughātaḥ* after *āśiṣi iti kim*. Bālamanoramā there explains the return to *aṇ*. The readings agree with `wish_and_apa` and `human_baseline`. The [Nyāsa on 3.2.1](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm) ties the object to 1.4.49.

The model predicts *śatruhau*, *śatruhāḥ*, *śatrughātau* and *śatrughātāḥ*. A wish concerning another event yields *śatrughātaḥ* in the singular. The speaker’s ranking alone fails the intended-object test.
