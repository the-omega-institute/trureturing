---
bibkey: kimberling2017a289004
authors: Clark Kimberling
year: 2017
title: "OEIS A289004: conjectured lengths of finite Pell word rewrite iterates"
doi: null
url: https://oeis.org/A289004
claim: "Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate of the mapping 00->0010, 01->001, 10->010, starting with 00; see A289001."
strata_touched:
  - D5/S1/Words/KimberlingA289004Refutation
license: citation-only
triage: anchor
---

# Kimberling's finite Pell word rewrite lengths

## Locator

Declared entry: <https://oeis.org/A289004>.

The [A289004 internal entry](https://oeis.org/A289004/internal), revision 15,
gives the conjecture in COMMENTS and the order-ten recurrence in FORMULA.
The MATHEMATICA initial vector and the [b-file](https://oeis.org/A289004/b289004.txt)
give 151 at index 8 and 257 at index 9, resolving the duplicate index 9 in
NAME and FORMULA. The offset is zero.

The [A289001 program](https://oeis.org/A289001/internal) starts at `00` and
applies `StringReplace[w[n - 1], {"00" -> "0010", "01" -> "001", "10" -> "010"}]`.
[Wolfram's StringReplace documentation](https://reference.wolfram.com/language/ref/StringReplace.html)
specifies a scan from successive original-input positions. A match resumes
the scan after the matched pair. With no match, the scan retains one input
letter and advances one position. The A289001 example `0010010 -> 00100100010`
exhibits terminal retention, which [A289035](https://oeis.org/A289035/internal)
also describes explicitly for its own rules.

Dekking and Keane, [*Two-block substitutions and morphic words*, Theorem 4](https://arxiv.org/abs/2202.13548v2),
identify the Pell fixed point and state that the substitution fails 2-block
stability on even finite words. The [A293077 comment](https://oeis.org/A293077/internal)
by Michel Dekking gives related counts for the terminal-removal variant.

The conjecture quotation is attributed to Clark Kimberling and OEIS under
CC-BY-SA-4.0.
