# Keeping the first sound of each abbreviation

Start at the first occurrence of the initial sound and stop at the position named by the capital letter. Count from one and include both ends. An extra copy of the same sound does not change the set.

The original table uses Ṇ in two places. Subscripts in the first column distinguish them. Giving each letter one position forces at least two changes. [Lean proves](../Panini/Starts.lean) that the only two-edit solution sends **aṆ₁ to aV** and **chaV to chaY**. This is an alternative encoding of 41 sets. It makes no claim about historical usage.

## 45 sound positions and 13 closing letters

a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h

V = 3, K = 5, Ṅ = 7, C = 9, Ṭ = 13, Ṇ = 14, M = 19, Ñ = 21, Ṣ = 24, Ś = 29, Y = 39, R = 44, L = 45

| Original | New | First | Last | Sounds in the interval |
|---|---|---:|---:|---|
| aK | aK | 1 | 5 | a i u ṛ ḷ |
| aC | aC | 1 | 9 | a i u ṛ ḷ e o ai au |
| aṬ | aṬ | 1 | 13 | a i u ṛ ḷ e o ai au h y v r |
| aṆ₁ | aV | 1 | 3 | a i u |
| aṆ₆ | aṆ | 1 | 14 | a i u ṛ ḷ e o ai au h y v r l |
| aM | aM | 1 | 19 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n |
| aL | aL | 1 | 45 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| aŚ | aŚ | 1 | 29 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| iK | iK | 2 | 5 | i u ṛ ḷ |
| iC | iC | 2 | 9 | i u ṛ ḷ e o ai au |
| iṆ₆ | iṆ | 2 | 14 | i u ṛ ḷ e o ai au h y v r l |
| uK | uK | 3 | 5 | u ṛ ḷ |
| eṄ | eṄ | 6 | 7 | e o |
| eC | eC | 6 | 9 | e o ai au |
| aiC | aiC | 8 | 9 | ai au |
| khaY | khaY | 30 | 39 | kh ph k p ch ṭh th c ṭ t |
| khaR | khaR | 30 | 44 | kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| ṅaM | ṅaM | 17 | 19 | ṅ ṇ n |
| caR | caR | 37 | 44 | c ṭ t k p ś ṣ s |
| chaV | chaY | 34 | 39 | ch ṭh th c ṭ t |
| jaŚ | jaŚ | 25 | 29 | j b g ḍ d |
| jhaY | jhaY | 20 | 39 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| jhaR | jhaR | 20 | 44 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| jhaL | jhaL | 20 | 45 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| jhaŚ | jhaŚ | 20 | 29 | jh bh gh ḍh dh j b g ḍ d |
| jhaṢ | jhaṢ | 20 | 24 | jh bh gh ḍh dh |
| baŚ | baŚ | 26 | 29 | b g ḍ d |
| bhaṢ | bhaṢ | 21 | 24 | bh gh ḍh dh |
| maY | maY | 16 | 39 | m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaÑ | yaÑ | 11 | 21 | y v r l ñ m ṅ ṇ n jh bh |
| yaṆ₆ | yaṆ | 11 | 14 | y v r l |
| yaM | yaM | 11 | 19 | y v r l ñ m ṅ ṇ n |
| yaY | yaY | 11 | 39 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaR | yaR | 11 | 44 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| raL | raL | 13 | 45 | r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaL | vaL | 12 | 45 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaŚ | vaŚ | 12 | 29 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| śaR | śaR | 42 | 44 | ś ṣ s |
| śaL | śaL | 42 | 45 | ś ṣ s h |
| haL | haL | 10 | 45 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| haŚ | haŚ | 10 | 29 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |

## Where the sequence changes

All 41 sound sets agree. The original sequences below use the full traditional intervals, including the last h of aL and haL. These twelve groups contain both kh and ch. [Lean proves](../Panini/Recital.lean) that none can retain its original sequence with 45 positions, 13 cuts and the prescribed starting sounds. The other 29 sequences agree exactly in this construction.

The four Y groups used to finish with p and now finish with t. The other eight groups gain an extra k and p. A calculation that uses only membership cannot see these differences.

| Original | Original length | New length | Last sound before | Last sound after |
|---|---:|---:|---|---|
| aL | 43 | 45 | h | h |
| khaY | 10 | 10 | p | t |
| khaR | 13 | 15 | s | s |
| jhaY | 20 | 20 | p | t |
| jhaR | 23 | 25 | s | s |
| jhaL | 24 | 26 | h | h |
| maY | 24 | 24 | p | t |
| yaY | 29 | 29 | p | t |
| yaR | 32 | 34 | s | s |
| raL | 31 | 33 | h | h |
| vaL | 32 | 34 | h | h |
| haL | 34 | 36 | h | h |
