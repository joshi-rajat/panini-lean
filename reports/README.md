# Aṣṭādhyāyī proof index

**3,983 of 3,983 references** have at least one verified claim. The index links to **10,593 distinct Lean theorems** across 200 numbered modules and the separate case studies.

**3,983 of 3,983 have a certified local reading (100.00%).** **3,983** have [additional checks](extensions.md) beyond the initial studies. Additional checks alone cannot confer certification.

Open the [certificate register](certificates.md) for the rules, input domains, sources and separate AI review. See the [method](../docs/certification.md) for the checks that distinguish local certification from proof of the full grammar.

The [full index](coverage.csv) lists every theorem and its scope. **Certified** means the implementation matches the separately stated reading for all queries, including rejected alternatives, and passed the documented review. **Partial** means checked claims exist without an accepted certificate. **Open** means no proof is linked. None of these counts measures the percentage of Sanskrit grammar implemented.

The [inheritance report](inheritance.md) follows the recorded source pointers in all eight chapters.

See [connections between models](connections.md) for separate checks of which definitions appear together in a theorem or its dependencies.

The numbering follows [this edition](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt). [Catalog.lean](../Panini/Catalog.lean) proves that every reference in this numbering occurs in exactly one batch. Run `./verify.sh` to rebuild the index.

## Progress by chapter

Each sūtra appears once below. **First pass only** means it has a limited proof in the initial work and no further study. **Additional checks, still partial** includes pending reviews and readings held for revision. The [Lean index](CertifiedIndex.lean) checks the distinct local certificate count.

| Chapter | References | Certified locally | Additional checks, still partial | First pass only | No linked claim |
|---:|---:|---:|---:|---:|---:|
| 1 | 351 | 351 | 0 | 0 | 0 |
| 2 | 268 | 268 | 0 | 0 | 0 |
| 3 | 631 | 631 | 0 | 0 | 0 |
| 4 | 635 | 635 | 0 | 0 | 0 |
| 5 | 555 | 555 | 0 | 0 | 0 |
| 6 | 736 | 736 | 0 | 0 | 0 |
| 7 | 438 | 438 | 0 | 0 | 0 |
| 8 | 369 | 369 | 0 | 0 | 0 |
| All | 3,983 | 3,983 | 0 | 0 | 0 |

**All 3,983 numbers have a certified local reading.** The [Lean index](CertifiedIndex.lean) proves that every valid citation has an entry (`everyLocalReading`). Looking it up returns the matching program, specification and proof (`lookupExact`). Invalid numbers return no entry. How these readings work together remains open.

A lookup that returns a single number for each literal wording can get at most 3,914 of 3,983 entries right (`bestTextOnly`). Adding the nearest source of carried wording, using its text or recording its absence, retrieves every local proof (`lookupByWording`). See the [repeated texts](repeated.md) and [proof](../Panini/TextLookup.lean).

## Sections with a certified local reading at every number

For each section below, Lean proves that every valid number has an entry in the [certificate index](CertifiedIndex.lean). This gives a separate proof for each rule. How all of them interact remains open.

| Section | Rules | Lean theorem |
|---|---:|---|
| 1.1 | 75 | `pada_1_1` |
| 1.2 | 73 | `pada_1_2` |
| 1.3 | 93 | `pada_1_3` |
| 1.4 | 110 | `pada_1_4` |
| 2.1 | 72 | `pada_2_1` |
| 2.2 | 38 | `pada_2_2` |
| 2.3 | 73 | `pada_2_3` |
| 2.4 | 85 | `pada_2_4` |
| 3.1 | 150 | `pada_3_1` |
| 3.2 | 188 | `pada_3_2` |
| 3.3 | 176 | `pada_3_3` |
| 3.4 | 117 | `pada_3_4` |
| 4.1 | 178 | `pada_4_1` |
| 4.2 | 145 | `pada_4_2` |
| 4.3 | 168 | `pada_4_3` |
| 4.4 | 144 | `pada_4_4` |
| 5.1 | 136 | `pada_5_1` |
| 5.2 | 140 | `pada_5_2` |
| 5.3 | 119 | `pada_5_3` |
| 5.4 | 160 | `pada_5_4` |
| 6.1 | 223 | `pada_6_1` |
| 6.2 | 199 | `pada_6_2` |
| 6.3 | 139 | `pada_6_3` |
| 6.4 | 175 | `pada_6_4` |
| 7.1 | 103 | `pada_7_1` |
| 7.2 | 118 | `pada_7_2` |
| 7.3 | 120 | `pada_7_3` |
| 7.4 | 97 | `pada_7_4` |
| 8.1 | 74 | `pada_8_1` |
| 8.2 | 108 | `pada_8_2` |
| 8.3 | 119 | `pada_8_3` |
| 8.4 | 68 | `pada_8_4` |

`chapter_1` proves the same membership claim for all 351 numbers in Chapter 1.

`chapter_2` proves the same membership claim for all 268 numbers in Chapter 2.

`chapter_3` proves the same membership claim for all 631 numbers in Chapter 3.

`chapter_4` proves the same membership claim for all 635 numbers in Chapter 4.

`chapter_5` proves the same membership claim for all 555 numbers in Chapter 5.

`chapter_6` proves the same membership claim for all 736 numbers in Chapter 6.

`chapter_7` proves the same membership claim for all 438 numbers in Chapter 7.

`chapter_8` proves the same membership claim for all 369 numbers in Chapter 8.

## Numbered modules

The counts include any overlap with [the case studies](../Panini.lean).

| Source | First | Last | With proofs | No linked claim |
|---|---|---|---:|---|
| [B001](../Panini/Batch/B001.lean) | 1.1.1 | 1.1.20 | 20 | — |
| [B002](../Panini/Batch/B002.lean) | 1.1.21 | 1.1.40 | 20 | — |
| [B003](../Panini/Batch/B003.lean) | 1.1.41 | 1.1.60 | 20 | — |
| [B004](../Panini/Batch/B004.lean) | 1.1.61 | 1.2.5 | 20 | — |
| [B005](../Panini/Batch/B005.lean) | 1.2.6 | 1.2.25 | 20 | — |
| [B006](../Panini/Batch/B006.lean) | 1.2.26 | 1.2.45 | 20 | — |
| [B007](../Panini/Batch/B007.lean) | 1.2.46 | 1.2.65 | 20 | — |
| [B008](../Panini/Batch/B008.lean) | 1.2.66 | 1.3.12 | 20 | — |
| [B009](../Panini/Batch/B009.lean) | 1.3.13 | 1.3.32 | 20 | — |
| [B010](../Panini/Batch/B010.lean) | 1.3.33 | 1.3.52 | 20 | — |
| [B011](../Panini/Batch/B011.lean) | 1.3.53 | 1.3.72 | 20 | — |
| [B012](../Panini/Batch/B012.lean) | 1.3.73 | 1.3.92 | 20 | — |
| [B013](../Panini/Batch/B013.lean) | 1.3.93 | 1.4.19 | 20 | — |
| [B014](../Panini/Batch/B014.lean) | 1.4.20 | 1.4.39 | 20 | — |
| [B015](../Panini/Batch/B015.lean) | 1.4.40 | 1.4.59 | 20 | — |
| [B016](../Panini/Batch/B016.lean) | 1.4.60 | 1.4.79 | 20 | — |
| [B017](../Panini/Batch/B017.lean) | 1.4.80 | 1.4.99 | 20 | — |
| [B018](../Panini/Batch/B018.lean) | 1.4.100 | 2.1.9 | 20 | — |
| [B019](../Panini/Batch/B019.lean) | 2.1.10 | 2.1.29 | 20 | — |
| [B020](../Panini/Batch/B020.lean) | 2.1.30 | 2.1.49 | 20 | — |
| [B021](../Panini/Batch/B021.lean) | 2.1.50 | 2.1.69 | 20 | — |
| [B022](../Panini/Batch/B022.lean) | 2.1.70 | 2.2.17 | 20 | — |
| [B023](../Panini/Batch/B023.lean) | 2.2.18 | 2.2.37 | 20 | — |
| [B024](../Panini/Batch/B024.lean) | 2.2.38 | 2.3.19 | 20 | — |
| [B025](../Panini/Batch/B025.lean) | 2.3.20 | 2.3.39 | 20 | — |
| [B026](../Panini/Batch/B026.lean) | 2.3.40 | 2.3.59 | 20 | — |
| [B027](../Panini/Batch/B027.lean) | 2.3.60 | 2.4.6 | 20 | — |
| [B028](../Panini/Batch/B028.lean) | 2.4.7 | 2.4.26 | 20 | — |
| [B029](../Panini/Batch/B029.lean) | 2.4.27 | 2.4.46 | 20 | — |
| [B030](../Panini/Batch/B030.lean) | 2.4.47 | 2.4.66 | 20 | — |
| [B031](../Panini/Batch/B031.lean) | 2.4.67 | 3.1.1 | 20 | — |
| [B032](../Panini/Batch/B032.lean) | 3.1.2 | 3.1.21 | 20 | — |
| [B033](../Panini/Batch/B033.lean) | 3.1.22 | 3.1.41 | 20 | — |
| [B034](../Panini/Batch/B034.lean) | 3.1.42 | 3.1.61 | 20 | — |
| [B035](../Panini/Batch/B035.lean) | 3.1.62 | 3.1.81 | 20 | — |
| [B036](../Panini/Batch/B036.lean) | 3.1.82 | 3.1.101 | 20 | — |
| [B037](../Panini/Batch/B037.lean) | 3.1.102 | 3.1.121 | 20 | — |
| [B038](../Panini/Batch/B038.lean) | 3.1.122 | 3.1.141 | 20 | — |
| [B039](../Panini/Batch/B039.lean) | 3.1.142 | 3.2.11 | 20 | — |
| [B040](../Panini/Batch/B040.lean) | 3.2.12 | 3.2.31 | 20 | — |
| [B041](../Panini/Batch/B041.lean) | 3.2.32 | 3.2.51 | 20 | — |
| [B042](../Panini/Batch/B042.lean) | 3.2.52 | 3.2.71 | 20 | — |
| [B043](../Panini/Batch/B043.lean) | 3.2.72 | 3.2.91 | 20 | — |
| [B044](../Panini/Batch/B044.lean) | 3.2.92 | 3.2.111 | 20 | — |
| [B045](../Panini/Batch/B045.lean) | 3.2.112 | 3.2.131 | 20 | — |
| [B046](../Panini/Batch/B046.lean) | 3.2.132 | 3.2.151 | 20 | — |
| [B047](../Panini/Batch/B047.lean) | 3.2.152 | 3.2.171 | 20 | — |
| [B048](../Panini/Batch/B048.lean) | 3.2.172 | 3.3.3 | 20 | — |
| [B049](../Panini/Batch/B049.lean) | 3.3.4 | 3.3.23 | 20 | — |
| [B050](../Panini/Batch/B050.lean) | 3.3.24 | 3.3.43 | 20 | — |
| [B051](../Panini/Batch/B051.lean) | 3.3.44 | 3.3.63 | 20 | — |
| [B052](../Panini/Batch/B052.lean) | 3.3.64 | 3.3.83 | 20 | — |
| [B053](../Panini/Batch/B053.lean) | 3.3.84 | 3.3.103 | 20 | — |
| [B054](../Panini/Batch/B054.lean) | 3.3.104 | 3.3.123 | 20 | — |
| [B055](../Panini/Batch/B055.lean) | 3.3.124 | 3.3.143 | 20 | — |
| [B056](../Panini/Batch/B056.lean) | 3.3.144 | 3.3.163 | 20 | — |
| [B057](../Panini/Batch/B057.lean) | 3.3.164 | 3.4.7 | 20 | — |
| [B058](../Panini/Batch/B058.lean) | 3.4.8 | 3.4.27 | 20 | — |
| [B059](../Panini/Batch/B059.lean) | 3.4.28 | 3.4.47 | 20 | — |
| [B060](../Panini/Batch/B060.lean) | 3.4.48 | 3.4.67 | 20 | — |
| [B061](../Panini/Batch/B061.lean) | 3.4.68 | 3.4.87 | 20 | — |
| [B062](../Panini/Batch/B062.lean) | 3.4.88 | 3.4.107 | 20 | — |
| [B063](../Panini/Batch/B063.lean) | 3.4.108 | 4.1.10 | 20 | — |
| [B064](../Panini/Batch/B064.lean) | 4.1.11 | 4.1.30 | 20 | — |
| [B065](../Panini/Batch/B065.lean) | 4.1.31 | 4.1.50 | 20 | — |
| [B066](../Panini/Batch/B066.lean) | 4.1.51 | 4.1.70 | 20 | — |
| [B067](../Panini/Batch/B067.lean) | 4.1.71 | 4.1.90 | 20 | — |
| [B068](../Panini/Batch/B068.lean) | 4.1.91 | 4.1.110 | 20 | — |
| [B069](../Panini/Batch/B069.lean) | 4.1.111 | 4.1.130 | 20 | — |
| [B070](../Panini/Batch/B070.lean) | 4.1.131 | 4.1.150 | 20 | — |
| [B071](../Panini/Batch/B071.lean) | 4.1.151 | 4.1.170 | 20 | — |
| [B072](../Panini/Batch/B072.lean) | 4.1.171 | 4.2.12 | 20 | — |
| [B073](../Panini/Batch/B073.lean) | 4.2.13 | 4.2.32 | 20 | — |
| [B074](../Panini/Batch/B074.lean) | 4.2.33 | 4.2.52 | 20 | — |
| [B075](../Panini/Batch/B075.lean) | 4.2.53 | 4.2.72 | 20 | — |
| [B076](../Panini/Batch/B076.lean) | 4.2.73 | 4.2.92 | 20 | — |
| [B077](../Panini/Batch/B077.lean) | 4.2.93 | 4.2.112 | 20 | — |
| [B078](../Panini/Batch/B078.lean) | 4.2.113 | 4.2.132 | 20 | — |
| [B079](../Panini/Batch/B079.lean) | 4.2.133 | 4.3.7 | 20 | — |
| [B080](../Panini/Batch/B080.lean) | 4.3.8 | 4.3.27 | 20 | — |
| [B081](../Panini/Batch/B081.lean) | 4.3.28 | 4.3.47 | 20 | — |
| [B082](../Panini/Batch/B082.lean) | 4.3.48 | 4.3.67 | 20 | — |
| [B083](../Panini/Batch/B083.lean) | 4.3.68 | 4.3.87 | 20 | — |
| [B084](../Panini/Batch/B084.lean) | 4.3.88 | 4.3.107 | 20 | — |
| [B085](../Panini/Batch/B085.lean) | 4.3.108 | 4.3.127 | 20 | — |
| [B086](../Panini/Batch/B086.lean) | 4.3.128 | 4.3.147 | 20 | — |
| [B087](../Panini/Batch/B087.lean) | 4.3.148 | 4.3.167 | 20 | — |
| [B088](../Panini/Batch/B088.lean) | 4.3.168 | 4.4.19 | 20 | — |
| [B089](../Panini/Batch/B089.lean) | 4.4.20 | 4.4.39 | 20 | — |
| [B090](../Panini/Batch/B090.lean) | 4.4.40 | 4.4.59 | 20 | — |
| [B091](../Panini/Batch/B091.lean) | 4.4.60 | 4.4.79 | 20 | — |
| [B092](../Panini/Batch/B092.lean) | 4.4.80 | 4.4.99 | 20 | — |
| [B093](../Panini/Batch/B093.lean) | 4.4.100 | 4.4.119 | 20 | — |
| [B094](../Panini/Batch/B094.lean) | 4.4.120 | 4.4.139 | 20 | — |
| [B095](../Panini/Batch/B095.lean) | 4.4.140 | 5.1.15 | 20 | — |
| [B096](../Panini/Batch/B096.lean) | 5.1.16 | 5.1.35 | 20 | — |
| [B097](../Panini/Batch/B097.lean) | 5.1.36 | 5.1.55 | 20 | — |
| [B098](../Panini/Batch/B098.lean) | 5.1.56 | 5.1.75 | 20 | — |
| [B099](../Panini/Batch/B099.lean) | 5.1.76 | 5.1.95 | 20 | — |
| [B100](../Panini/Batch/B100.lean) | 5.1.96 | 5.1.115 | 20 | — |
| [B101](../Panini/Batch/B101.lean) | 5.1.116 | 5.1.135 | 20 | — |
| [B102](../Panini/Batch/B102.lean) | 5.1.136 | 5.2.19 | 20 | — |
| [B103](../Panini/Batch/B103.lean) | 5.2.20 | 5.2.39 | 20 | — |
| [B104](../Panini/Batch/B104.lean) | 5.2.40 | 5.2.59 | 20 | — |
| [B105](../Panini/Batch/B105.lean) | 5.2.60 | 5.2.79 | 20 | — |
| [B106](../Panini/Batch/B106.lean) | 5.2.80 | 5.2.99 | 20 | — |
| [B107](../Panini/Batch/B107.lean) | 5.2.100 | 5.2.119 | 20 | — |
| [B108](../Panini/Batch/B108.lean) | 5.2.120 | 5.2.139 | 20 | — |
| [B109](../Panini/Batch/B109.lean) | 5.2.140 | 5.3.19 | 20 | — |
| [B110](../Panini/Batch/B110.lean) | 5.3.20 | 5.3.39 | 20 | — |
| [B111](../Panini/Batch/B111.lean) | 5.3.40 | 5.3.59 | 20 | — |
| [B112](../Panini/Batch/B112.lean) | 5.3.60 | 5.3.79 | 20 | — |
| [B113](../Panini/Batch/B113.lean) | 5.3.80 | 5.3.99 | 20 | — |
| [B114](../Panini/Batch/B114.lean) | 5.3.100 | 5.3.119 | 20 | — |
| [B115](../Panini/Batch/B115.lean) | 5.4.1 | 5.4.20 | 20 | — |
| [B116](../Panini/Batch/B116.lean) | 5.4.21 | 5.4.40 | 20 | — |
| [B117](../Panini/Batch/B117.lean) | 5.4.41 | 5.4.60 | 20 | — |
| [B118](../Panini/Batch/B118.lean) | 5.4.61 | 5.4.80 | 20 | — |
| [B119](../Panini/Batch/B119.lean) | 5.4.81 | 5.4.100 | 20 | — |
| [B120](../Panini/Batch/B120.lean) | 5.4.101 | 5.4.120 | 20 | — |
| [B121](../Panini/Batch/B121.lean) | 5.4.121 | 5.4.140 | 20 | — |
| [B122](../Panini/Batch/B122.lean) | 5.4.141 | 5.4.160 | 20 | — |
| [B123](../Panini/Batch/B123.lean) | 6.1.1 | 6.1.20 | 20 | — |
| [B124](../Panini/Batch/B124.lean) | 6.1.21 | 6.1.40 | 20 | — |
| [B125](../Panini/Batch/B125.lean) | 6.1.41 | 6.1.60 | 20 | — |
| [B126](../Panini/Batch/B126.lean) | 6.1.61 | 6.1.80 | 20 | — |
| [B127](../Panini/Batch/B127.lean) | 6.1.81 | 6.1.100 | 20 | — |
| [B128](../Panini/Batch/B128.lean) | 6.1.101 | 6.1.120 | 20 | — |
| [B129](../Panini/Batch/B129.lean) | 6.1.121 | 6.1.140 | 20 | — |
| [B130](../Panini/Batch/B130.lean) | 6.1.141 | 6.1.160 | 20 | — |
| [B131](../Panini/Batch/B131.lean) | 6.1.161 | 6.1.180 | 20 | — |
| [B132](../Panini/Batch/B132.lean) | 6.1.181 | 6.1.200 | 20 | — |
| [B133](../Panini/Batch/B133.lean) | 6.1.201 | 6.1.220 | 20 | — |
| [B134](../Panini/Batch/B134.lean) | 6.1.221 | 6.2.17 | 20 | — |
| [B135](../Panini/Batch/B135.lean) | 6.2.18 | 6.2.37 | 20 | — |
| [B136](../Panini/Batch/B136.lean) | 6.2.38 | 6.2.57 | 20 | — |
| [B137](../Panini/Batch/B137.lean) | 6.2.58 | 6.2.77 | 20 | — |
| [B138](../Panini/Batch/B138.lean) | 6.2.78 | 6.2.97 | 20 | — |
| [B139](../Panini/Batch/B139.lean) | 6.2.98 | 6.2.117 | 20 | — |
| [B140](../Panini/Batch/B140.lean) | 6.2.118 | 6.2.137 | 20 | — |
| [B141](../Panini/Batch/B141.lean) | 6.2.138 | 6.2.157 | 20 | — |
| [B142](../Panini/Batch/B142.lean) | 6.2.158 | 6.2.177 | 20 | — |
| [B143](../Panini/Batch/B143.lean) | 6.2.178 | 6.2.197 | 20 | — |
| [B144](../Panini/Batch/B144.lean) | 6.2.198 | 6.3.18 | 20 | — |
| [B145](../Panini/Batch/B145.lean) | 6.3.19 | 6.3.38 | 20 | — |
| [B146](../Panini/Batch/B146.lean) | 6.3.39 | 6.3.58 | 20 | — |
| [B147](../Panini/Batch/B147.lean) | 6.3.59 | 6.3.78 | 20 | — |
| [B148](../Panini/Batch/B148.lean) | 6.3.79 | 6.3.98 | 20 | — |
| [B149](../Panini/Batch/B149.lean) | 6.3.99 | 6.3.118 | 20 | — |
| [B150](../Panini/Batch/B150.lean) | 6.3.119 | 6.3.138 | 20 | — |
| [B151](../Panini/Batch/B151.lean) | 6.3.139 | 6.4.19 | 20 | — |
| [B152](../Panini/Batch/B152.lean) | 6.4.20 | 6.4.39 | 20 | — |
| [B153](../Panini/Batch/B153.lean) | 6.4.40 | 6.4.59 | 20 | — |
| [B154](../Panini/Batch/B154.lean) | 6.4.60 | 6.4.79 | 20 | — |
| [B155](../Panini/Batch/B155.lean) | 6.4.80 | 6.4.99 | 20 | — |
| [B156](../Panini/Batch/B156.lean) | 6.4.100 | 6.4.119 | 20 | — |
| [B157](../Panini/Batch/B157.lean) | 6.4.120 | 6.4.139 | 20 | — |
| [B158](../Panini/Batch/B158.lean) | 6.4.140 | 6.4.159 | 20 | — |
| [B159](../Panini/Batch/B159.lean) | 6.4.160 | 7.1.4 | 20 | — |
| [B160](../Panini/Batch/B160.lean) | 7.1.5 | 7.1.24 | 20 | — |
| [B161](../Panini/Batch/B161.lean) | 7.1.25 | 7.1.44 | 20 | — |
| [B162](../Panini/Batch/B162.lean) | 7.1.45 | 7.1.64 | 20 | — |
| [B163](../Panini/Batch/B163.lean) | 7.1.65 | 7.1.84 | 20 | — |
| [B164](../Panini/Batch/B164.lean) | 7.1.85 | 7.2.1 | 20 | — |
| [B165](../Panini/Batch/B165.lean) | 7.2.2 | 7.2.21 | 20 | — |
| [B166](../Panini/Batch/B166.lean) | 7.2.22 | 7.2.41 | 20 | — |
| [B167](../Panini/Batch/B167.lean) | 7.2.42 | 7.2.61 | 20 | — |
| [B168](../Panini/Batch/B168.lean) | 7.2.62 | 7.2.81 | 20 | — |
| [B169](../Panini/Batch/B169.lean) | 7.2.82 | 7.2.101 | 20 | — |
| [B170](../Panini/Batch/B170.lean) | 7.2.102 | 7.3.3 | 20 | — |
| [B171](../Panini/Batch/B171.lean) | 7.3.4 | 7.3.23 | 20 | — |
| [B172](../Panini/Batch/B172.lean) | 7.3.24 | 7.3.43 | 20 | — |
| [B173](../Panini/Batch/B173.lean) | 7.3.44 | 7.3.63 | 20 | — |
| [B174](../Panini/Batch/B174.lean) | 7.3.64 | 7.3.83 | 20 | — |
| [B175](../Panini/Batch/B175.lean) | 7.3.84 | 7.3.103 | 20 | — |
| [B176](../Panini/Batch/B176.lean) | 7.3.104 | 7.4.3 | 20 | — |
| [B177](../Panini/Batch/B177.lean) | 7.4.4 | 7.4.23 | 20 | — |
| [B178](../Panini/Batch/B178.lean) | 7.4.24 | 7.4.43 | 20 | — |
| [B179](../Panini/Batch/B179.lean) | 7.4.44 | 7.4.63 | 20 | — |
| [B180](../Panini/Batch/B180.lean) | 7.4.64 | 7.4.83 | 20 | — |
| [B181](../Panini/Batch/B181.lean) | 7.4.84 | 8.1.6 | 20 | — |
| [B182](../Panini/Batch/B182.lean) | 8.1.7 | 8.1.26 | 20 | — |
| [B183](../Panini/Batch/B183.lean) | 8.1.27 | 8.1.46 | 20 | — |
| [B184](../Panini/Batch/B184.lean) | 8.1.47 | 8.1.65 | 19 | — |
| [B185](../Panini/Batch/B185.lean) | 8.1.66 | 8.2.10 | 19 | — |
| [B186](../Panini/Batch/B186.lean) | 8.2.11 | 8.2.29 | 19 | — |
| [B187](../Panini/Batch/B187.lean) | 8.2.30 | 8.2.48 | 19 | — |
| [B188](../Panini/Batch/B188.lean) | 8.2.49 | 8.2.67 | 19 | — |
| [B189](../Panini/Batch/B189.lean) | 8.2.68 | 8.2.86 | 19 | — |
| [B190](../Panini/Batch/B190.lean) | 8.2.87 | 8.2.105 | 19 | — |
| [B191](../Panini/Batch/B191.lean) | 8.2.106 | 8.3.16 | 19 | — |
| [B192](../Panini/Batch/B192.lean) | 8.3.17 | 8.3.35 | 19 | — |
| [B193](../Panini/Batch/B193.lean) | 8.3.36 | 8.3.54 | 19 | — |
| [B194](../Panini/Batch/B194.lean) | 8.3.55 | 8.3.73 | 19 | — |
| [B195](../Panini/Batch/B195.lean) | 8.3.74 | 8.3.92 | 19 | — |
| [B196](../Panini/Batch/B196.lean) | 8.3.93 | 8.3.111 | 19 | — |
| [B197](../Panini/Batch/B197.lean) | 8.3.112 | 8.4.11 | 19 | — |
| [B198](../Panini/Batch/B198.lean) | 8.4.12 | 8.4.30 | 19 | — |
| [B199](../Panini/Batch/B199.lean) | 8.4.31 | 8.4.49 | 19 | — |
| [B200](../Panini/Batch/B200.lean) | 8.4.50 | 8.4.68 | 19 | — |
