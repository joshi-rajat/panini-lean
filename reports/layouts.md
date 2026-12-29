# Four optimal layouts

Each table represents the same 41 sound sets. Count from one and include both ends. A sound such as *kh* occupies one position. If the same sound appears twice in an interval, it contributes one member to the set. The subscripts on Ṇ distinguish rows 1 and 6 of the traditional table.

The [interval search](../Panini/Decode.lean) reconstructs every row from the sound list and cuts. The [budget theorem](../Panini/Design.lean) proves optimality.

## 14 cuts and 43 sound positions

a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s h

Cut after positions 3, 5, 7, 9, 13, 14, 19, 21, 24, 29, 37, 39, 42, 43.

| Class | First | Last | Sounds in the interval |
|---|---:|---:|---|
| aK | 1 | 5 | a i u ṛ ḷ |
| aC | 1 | 9 | a i u ṛ ḷ e o ai au |
| aṬ | 1 | 13 | a i u ṛ ḷ e o ai au h y v r |
| aṆ₁ | 1 | 3 | a i u |
| aṆ₆ | 1 | 14 | a i u ṛ ḷ e o ai au h y v r l |
| aM | 1 | 19 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n |
| aL | 1 | 42 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s |
| aŚ | 1 | 29 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| iK | 2 | 5 | i u ṛ ḷ |
| iC | 2 | 9 | i u ṛ ḷ e o ai au |
| iṆ₆ | 2 | 14 | i u ṛ ḷ e o ai au h y v r l |
| uK | 3 | 5 | u ṛ ḷ |
| eṄ | 6 | 7 | e o |
| eC | 6 | 9 | e o ai au |
| aiC | 8 | 9 | ai au |
| khaY | 30 | 39 | kh ph ch ṭh th c ṭ t k p |
| khaR | 30 | 42 | kh ph ch ṭh th c ṭ t k p ś ṣ s |
| ṅaM | 17 | 19 | ṅ ṇ n |
| caR | 35 | 42 | c ṭ t k p ś ṣ s |
| chaV | 32 | 37 | ch ṭh th c ṭ t |
| jaŚ | 25 | 29 | j b g ḍ d |
| jhaY | 20 | 39 | jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p |
| jhaR | 20 | 42 | jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s |
| jhaL | 20 | 43 | jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s h |
| jhaŚ | 20 | 29 | jh bh gh ḍh dh j b g ḍ d |
| jhaṢ | 20 | 24 | jh bh gh ḍh dh |
| baŚ | 26 | 29 | b g ḍ d |
| bhaṢ | 21 | 24 | bh gh ḍh dh |
| maY | 16 | 39 | m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p |
| yaÑ | 11 | 21 | y v r l ñ m ṅ ṇ n jh bh |
| yaṆ₆ | 11 | 14 | y v r l |
| yaM | 11 | 19 | y v r l ñ m ṅ ṇ n |
| yaY | 11 | 39 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p |
| yaR | 11 | 42 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s |
| raL | 13 | 43 | r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s h |
| vaL | 12 | 43 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s h |
| vaŚ | 12 | 29 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| śaR | 40 | 42 | ś ṣ s |
| śaL | 40 | 43 | ś ṣ s h |
| haL | 10 | 42 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph ch ṭh th c ṭ t k p ś ṣ s |
| haŚ | 10 | 29 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |

## 13 cuts and 45 sound positions

a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h

Cut after positions 3, 5, 7, 9, 13, 14, 19, 21, 24, 29, 39, 44, 45.

| Class | First | Last | Sounds in the interval |
|---|---:|---:|---|
| aK | 1 | 5 | a i u ṛ ḷ |
| aC | 1 | 9 | a i u ṛ ḷ e o ai au |
| aṬ | 1 | 13 | a i u ṛ ḷ e o ai au h y v r |
| aṆ₁ | 1 | 3 | a i u |
| aṆ₆ | 1 | 14 | a i u ṛ ḷ e o ai au h y v r l |
| aM | 1 | 19 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n |
| aL | 1 | 44 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| aŚ | 1 | 29 | a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| iK | 2 | 5 | i u ṛ ḷ |
| iC | 2 | 9 | i u ṛ ḷ e o ai au |
| iṆ₆ | 2 | 14 | i u ṛ ḷ e o ai au h y v r l |
| uK | 3 | 5 | u ṛ ḷ |
| eṄ | 6 | 7 | e o |
| eC | 6 | 9 | e o ai au |
| aiC | 8 | 9 | ai au |
| khaY | 30 | 39 | kh ph k p ch ṭh th c ṭ t |
| khaR | 30 | 44 | kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| ṅaM | 17 | 19 | ṅ ṇ n |
| caR | 37 | 44 | c ṭ t k p ś ṣ s |
| chaV | 34 | 39 | ch ṭh th c ṭ t |
| jaŚ | 25 | 29 | j b g ḍ d |
| jhaY | 20 | 39 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| jhaR | 20 | 44 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| jhaL | 20 | 45 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| jhaŚ | 20 | 29 | jh bh gh ḍh dh j b g ḍ d |
| jhaṢ | 20 | 24 | jh bh gh ḍh dh |
| baŚ | 26 | 29 | b g ḍ d |
| bhaṢ | 21 | 24 | bh gh ḍh dh |
| maY | 16 | 39 | m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaÑ | 11 | 21 | y v r l ñ m ṅ ṇ n jh bh |
| yaṆ₆ | 11 | 14 | y v r l |
| yaM | 11 | 19 | y v r l ñ m ṅ ṇ n |
| yaY | 11 | 39 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaR | 11 | 44 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| raL | 13 | 45 | r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaL | 12 | 45 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaŚ | 12 | 29 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| śaR | 42 | 44 | ś ṣ s |
| śaL | 42 | 45 | ś ṣ s h |
| haL | 10 | 44 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| haŚ | 10 | 29 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |

## 12 cuts and 49 sound positions

h y v r a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h

Cut after positions 7, 9, 11, 13, 18, 23, 25, 28, 33, 43, 48, 49.

| Class | First | Last | Sounds in the interval |
|---|---:|---:|---|
| aK | 5 | 9 | a i u ṛ ḷ |
| aC | 5 | 13 | a i u ṛ ḷ e o ai au |
| aṬ | 1 | 13 | h y v r a i u ṛ ḷ e o ai au |
| aṆ₁ | 5 | 7 | a i u |
| aṆ₆ | 1 | 18 | h y v r a i u ṛ ḷ e o ai au h y v r l |
| aM | 1 | 23 | h y v r a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n |
| aL | 1 | 48 | h y v r a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| aŚ | 1 | 33 | h y v r a i u ṛ ḷ e o ai au h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| iK | 6 | 9 | i u ṛ ḷ |
| iC | 6 | 13 | i u ṛ ḷ e o ai au |
| iṆ₆ | 6 | 18 | i u ṛ ḷ e o ai au h y v r l |
| uK | 7 | 9 | u ṛ ḷ |
| eṄ | 10 | 11 | e o |
| eC | 10 | 13 | e o ai au |
| aiC | 12 | 13 | ai au |
| khaY | 34 | 43 | kh ph k p ch ṭh th c ṭ t |
| khaR | 34 | 48 | kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| ṅaM | 21 | 23 | ṅ ṇ n |
| caR | 41 | 48 | c ṭ t k p ś ṣ s |
| chaV | 38 | 43 | ch ṭh th c ṭ t |
| jaŚ | 29 | 33 | j b g ḍ d |
| jhaY | 24 | 43 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| jhaR | 24 | 48 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| jhaL | 24 | 49 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| jhaŚ | 24 | 33 | jh bh gh ḍh dh j b g ḍ d |
| jhaṢ | 24 | 28 | jh bh gh ḍh dh |
| baŚ | 30 | 33 | b g ḍ d |
| bhaṢ | 25 | 28 | bh gh ḍh dh |
| maY | 20 | 43 | m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaÑ | 15 | 25 | y v r l ñ m ṅ ṇ n jh bh |
| yaṆ₆ | 15 | 18 | y v r l |
| yaM | 15 | 23 | y v r l ñ m ṅ ṇ n |
| yaY | 15 | 43 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaR | 15 | 48 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| raL | 17 | 49 | r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaL | 16 | 49 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaŚ | 16 | 33 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| śaR | 46 | 48 | ś ṣ s |
| śaL | 46 | 49 | ś ṣ s h |
| haL | 14 | 48 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| haŚ | 14 | 33 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |

## 11 cuts and 58 sound positions

jh bh ñ m ṅ ṇ n l y v r h e o ai au i ṛ ḷ u i a h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h

Cut after positions 11, 14, 16, 20, 22, 32, 37, 42, 52, 57, 58.

| Class | First | Last | Sounds in the interval |
|---|---:|---:|---|
| aK | 17 | 22 | i ṛ ḷ u i a |
| aC | 13 | 22 | e o ai au i ṛ ḷ u i a |
| aṬ | 9 | 22 | y v r h e o ai au i ṛ ḷ u i a |
| aṆ₁ | 20 | 22 | u i a |
| aṆ₆ | 8 | 22 | l y v r h e o ai au i ṛ ḷ u i a |
| aM | 3 | 22 | ñ m ṅ ṇ n l y v r h e o ai au i ṛ ḷ u i a |
| aL | 1 | 57 | jh bh ñ m ṅ ṇ n l y v r h e o ai au i ṛ ḷ u i a h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| aŚ | 1 | 42 | jh bh ñ m ṅ ṇ n l y v r h e o ai au i ṛ ḷ u i a h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| iK | 17 | 20 | i ṛ ḷ u |
| iC | 13 | 20 | e o ai au i ṛ ḷ u |
| iṆ₆ | 8 | 20 | l y v r h e o ai au i ṛ ḷ u |
| uK | 18 | 20 | ṛ ḷ u |
| eṄ | 13 | 14 | e o |
| eC | 13 | 16 | e o ai au |
| aiC | 15 | 16 | ai au |
| khaY | 43 | 52 | kh ph k p ch ṭh th c ṭ t |
| khaR | 43 | 57 | kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| ṅaM | 30 | 32 | ṅ ṇ n |
| caR | 50 | 57 | c ṭ t k p ś ṣ s |
| chaV | 47 | 52 | ch ṭh th c ṭ t |
| jaŚ | 38 | 42 | j b g ḍ d |
| jhaY | 33 | 52 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| jhaR | 33 | 57 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| jhaL | 33 | 58 | jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| jhaŚ | 33 | 42 | jh bh gh ḍh dh j b g ḍ d |
| jhaṢ | 33 | 37 | jh bh gh ḍh dh |
| baŚ | 39 | 42 | b g ḍ d |
| bhaṢ | 34 | 37 | bh gh ḍh dh |
| maY | 29 | 52 | m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaÑ | 1 | 11 | jh bh ñ m ṅ ṇ n l y v r |
| yaṆ₆ | 8 | 11 | l y v r |
| yaM | 3 | 11 | ñ m ṅ ṇ n l y v r |
| yaY | 24 | 52 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t |
| yaR | 24 | 57 | y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| raL | 26 | 58 | r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaL | 25 | 58 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s h |
| vaŚ | 25 | 42 | v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |
| śaR | 55 | 57 | ś ṣ s |
| śaL | 55 | 58 | ś ṣ s h |
| haL | 23 | 57 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d kh ph k p ch ṭh th c ṭ t k p ś ṣ s |
| haŚ | 23 | 42 | h y v r l ñ m ṅ ṇ n jh bh gh ḍh dh j b g ḍ d |

