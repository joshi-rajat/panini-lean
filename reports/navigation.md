# The smallest index for following earlier sources

**3,923 links suffice, and every one is necessary.** The chosen edition has 20,890 distinct direct links to earlier sūtras. Starting anywhere in the book and following the smaller index reaches exactly the same set of source rows. Every minimum index keeps the same links.

[Lean checks the minimum](../Panini/Reduction.lean) and the result for any list of starting references. It permits competing indexes with shortcuts, repeated links or loops. The comparison counts all outgoing links in the 3,983 rows.

## What the smaller index leaves out

A short index takes more steps to follow. For example, the edition links 6.1.123 directly to 6.1.77. The minimum index takes this route.

6.1.123 → 6.1.122 → 6.1.115 → 6.1.109 → 6.1.107 → 6.1.101 → 6.1.84 → 6.1.77

This is a way to look up source numbers. An intermediate rule may inherit different words. Consult the [original numerical fields](inheritance.csv) and the edition for the actual content of each link.

[All rows](navigation.csv) · [One route for every original link](routes.csv)

## Rows that need two links

Of the 3,983 rows, 71 have no earlier source, 3,901 need one link each and 11 need two.

| Starting sūtra | Earlier sources to keep |
|---|---|
| 1.1.3 | 1.1.1, 1.1.2 |
| 2.3.32 | 2.3.28, 2.3.31 |
| 2.3.44 | 2.3.36, 2.3.43 |
| 4.3.23 | 4.2.92, 4.3.11 |
| 6.2.144 | 6.2.14, 6.2.111 |
| 6.2.145 | 6.2.111, 6.2.143 |
| 6.2.152 | 6.2.111, 6.2.143 |
| 6.2.153 | 6.2.111, 6.2.143 |
| 6.2.155 | 6.2.111, 6.2.143 |
| 6.2.162 | 6.2.111, 6.2.143 |
| 6.2.199 | 6.2.111, 6.2.143 |

## Cost of finding a direct source again

These distances come from an [independent reconstruction](../tools/reduction.py) of the index. It checks all reachable pairs and the shortest routes through the retained links.

| Steps in the minimum index | Original links |
|---:|---:|
| 1 | 3,923 |
| 2 | 2,876 |
| 3 | 2,278 |
| 4 | 1,834 |
| 5 | 1,376 |
| 6 | 1,121 |
| 7 | 1,063 |
| 8 | 1,229 |
| 9 | 1,338 |
| 10 | 1,286 |
| 11 | 1,121 |
| 12 | 738 |
| 13 | 405 |
| 14 | 202 |
| 15 | 62 |
| 16 | 24 |
| 17 | 11 |
| 18 | 3 |
