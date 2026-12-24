---
bibkey: petrides2022shiftregisters
authors: George Petrides
year: 2022
title: "A number theoretic view on binary shift registers"
doi: 10.1007/s12095-022-00562-x
url: https://doi.org/10.1007/s12095-022-00562-x
claim: "For words of n bits, the pure circulating register has (1/k) times the sum over d dividing k of mu(d) 2^(k/d) cycles of length k when k divides n. For the register that also complements the bit carried around, every cycle length is even and divides 2n but not n, and the number of cycles of each length is given by a similar formula."
strata_touched:
  - D5/S3/Combinatorics/GroupWords/TwistedRotationFixedWords
license: citation-only
triage: anchor
---

# Petrides on the cycles of two binary shift registers

## Verified locator

The published article is Cryptography and Communications 14(5), 1067-1080. Its bibliographic record was read. The published text was not opened for this note. Its section numbers are taken from an earlier check of that text. The statements were read in the conference text of the same title, Sequences and Their Applications (SETA) 2020, paper 24. Example 1 defines the two registers. Propositions 7 and 8 treat the pure circulating register, Propositions 15 and 16 the complementary circulating register. The corresponding sections of the published article are 3.1 and 3.2, where the numbering is different. [Published version](https://doi.org/10.1007/s12095-022-00562-x) · [Conference text](https://seta-2020.etu.ru/assets/files/program/paper/paper-24.pdf)

## Formal scope

The pure circulating register rotates a word of n bits by one place. The complementary circulating register rotates it and complements the one bit carried around. In the notation of the Lean theorem these are A = {0,1} and N = n, with every map the identity, and with the complement in one slot and the identity in the others. In the first case the composite once around the ring is the identity. In the second case it is the complement. An even power of it is the identity and an odd power has no fixed point.

The paper counts cycles by their exact length. The Lean theorem counts the words fixed by each power, which is the sum of length times number of cycles over the lengths that divide the exponent. The two forms are related by Möbius inversion, which is not formalized. The conference text does not treat other alphabets, a map in every slot, or maps that are not bijective.
