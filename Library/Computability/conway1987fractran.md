---
bibkey: conway1987fractran
authors: J. H. Conway
year: 1987
title: "FRACTRAN: A Simple Universal Programming Language for Arithmetic"
doi: 10.1007/978-1-4612-4808-8_2
claim: "Introduces programs given by finite lists of fractions, which act on a natural number by multiplying it with the first fraction that gives an integer."
strata_touched:
  - D5/S0/Computability/GuardedRules/FractionCommutation
  - D5/S0/Computability/SinglePrimeQuaternion/Machine
  - D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms
license: citation-only
triage: anchor
---

# FRACTRAN

A program is a finite list of positive fractions. From a natural number $N$ one
step multiplies $N$ by the first fraction $f$ in the list for which $fN$ is an
integer, and the program stops when there is no such fraction. Writing $N$ as a
product of prime powers turns a fraction $A/D$ in lowest terms into a rule on
the exponents: the exponents of $D$ must be present, they are subtracted, and
the exponents of $A$ are added.

The source is cited for the language itself. It is not cited for a criterion
that decides when the maps of two fractions commute.

## Verified locator

- DOI: https://doi.org/10.1007/978-1-4612-4808-8_2
- *Open Problems in Communication and Computation*, Springer, 1987, pp. 4–26.
