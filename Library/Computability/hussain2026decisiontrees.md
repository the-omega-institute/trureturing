---
bibkey: hussain2026decisiontrees
authors: Shahid Hussain
year: 2026
title: Decision trees for subword-closed languages over arbitrary finite alphabets
doi: 10.48550/arXiv.2611.27454
url: https://arxiv.org/abs/2611.27454v1
claim: "Question 3 asks whether deterministic recognition depth is eventually constant when Hom and Het are finite. Question 4 asks whether the two membership depths always coincide."
strata_touched:
  - D5/S3/Observer/Budget/HussainRecognitionDepth
  - D5/S3/Observer/Budget/HussainMembershipDepth
license: citation-only
triage: anchor
---

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2611.27454

Source version: https://arxiv.org/abs/2611.27454v1

Section 6, Question 3 asks:

> In case (c), is $h^{\mathrm{rd}}_L(n)$ eventually constant?

Case (c) is Theorem 1(c). Its hypotheses are a finite alphabet with at
least two letters, a language closed under scattered subwords, and
finite Hom and Het. The theorem gives uniform boundedness of the
recognition depth. Question 3 asks for equality to one constant on a tail.
[Question 3](https://arxiv.org/html/2611.27454v1#S6.I1.i3.p1.1) · [Theorem 1](https://arxiv.org/html/2611.27454v1#Thmtheorem1)

Definitions 3–6 specify the deterministic tree, its complete paths and
their required labels on the length-$n$ promise. Definition 8 takes the
maximum over all complete paths and sets the optimum to zero when the
promise is empty. [Definitions 3–8](https://arxiv.org/html/2611.27454v1#S2)

The two exponent sets use the patterns $a^e b a^e$ and $a^e b^e$,
respectively, with $a\ne b$. The finite-dimension hypotheses are
equivalent to finiteness of those sets, with the empty-set dimension
convention included. [§3, Definition 9 (Hom)](https://arxiv.org/html/2611.27454v1#Thmdefinition9) · [§3, Definition 10 (Het)](https://arxiv.org/html/2611.27454v1#Thmdefinition10)

## Membership depth

Section 6, Question 4 asks:

> Do $h^{\mathrm{md}}_L(n)$ and $h^{\mathrm{ma}}_L(n)$ coincide for every subword-closed language $L$ and every $n$?

Section 2 takes a finite alphabet of size at least two and a positive word
length. Under Definition 7 every word of that length must admit a complete
path, and all compatible complete paths give its correct membership label
in $\{0,1\}$. Definition 8 counts query nodes and takes the maximum over
all complete paths. Proposition 1 characterizes arbitrary membership
depth by the maximum minimum certificate size over all words of that
length. Both membership depths are zero when the member slice is empty.
[Question 4](https://arxiv.org/html/2611.27454v1#S6.I1.i4.p1.1) · [Definitions 3–8 and Proposition 1](https://arxiv.org/html/2611.27454v1#S2)
