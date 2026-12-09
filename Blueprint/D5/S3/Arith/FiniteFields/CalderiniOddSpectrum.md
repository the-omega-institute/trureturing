# Calderini's odd-degree differential spectrum

## Abstract

The differential spectrum of inverse plus fifth power over fields of odd binary degree.

**Definition 1.1 (The perturbed inverse).**

Lean statement: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.inversePlusFifth`

*Formalization.* `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.inversePlusFifth` (`✓ std3`).

*Citation.* Marco Calderini (2026). *On the Differential 4-Uniformity of Polynomial Perturbations of the Inverse Function*. DOI: [10.48550/arXiv.2612.04615](https://doi.org/10.48550/arXiv.2612.04615). URL: <https://arxiv.org/abs/2612.04615v1>.

*Commentary.*

On a field F, set f(x) = x⁻¹ + x⁵, with f(0) = 0.

**Definition 1.2 (A difference fiber).**

Lean statement: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.fiberSize`

*Formalization.* `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.fiberSize` (`✓ std3`).

*Citation.* Marco Calderini (2026). *On the Differential 4-Uniformity of Polynomial Perturbations of the Inverse Function*. DOI: [10.48550/arXiv.2612.04615](https://doi.org/10.48550/arXiv.2612.04615). URL: <https://arxiv.org/abs/2612.04615v1>.

*Commentary.*

For a unit a and any b in F, count the inputs x with f(x+a) + f(x) = b.

**Definition 1.3 (The spectrum multiplicity).**

Lean statement: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.multiplicity`

*Formalization.* `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.multiplicity` (`✓ std3`).

*Citation.* Marco Calderini (2026). *On the Differential 4-Uniformity of Polynomial Perturbations of the Inverse Function*. DOI: [10.48550/arXiv.2612.04615](https://doi.org/10.48550/arXiv.2612.04615). URL: <https://arxiv.org/abs/2612.04615v1>.

*Commentary.*

For a natural number k, count the ordered pairs (a,b) in Fˣ × F with fiber size k.

**Theorem 1.4 (Exact spectrum for every odd degree at least three).**

Lean statement: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result` (`✓ std3`). ∎

*Resolves.* `Problems/calderini-odd-degree-differential-spectrum` (proved) by `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"calderini-odd-degree-differential-spectrum","declaration_gid":"D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marco Calderini (2026). *On the Differential 4-Uniformity of Polynomial Perturbations of the Inverse Function*. DOI: [10.48550/arXiv.2612.04615](https://doi.org/10.48550/arXiv.2612.04615). URL: <https://arxiv.org/abs/2612.04615v1>.

*Commentary.*

Let m ≥ 3 be odd and let F be any field with q = 2ᵐ elements. The multiplicities are ω₂ = 2^(2m−2), ω₄ = 2^(m−2)(2^(m−1)−1), and ω₀ = (q−1)q − ω₂ − ω₄. All other multiplicities vanish. This is the spectrum conjectured in Remark 8.10 of arXiv:2612.04615v1 and repeated in question (5) of its final list.

Write y = x/a, c = a⁻⁶, d = a⁻⁵b + 1, and s = y²+y. The label change is bijective since 6 is coprime to q−1. The map from y to s is two-to-one onto the trace-zero elements. Each nonzero trace-zero root of s³+s²+ds+c contributes two inputs, and the inputs y = 0,1 contribute two when d = c.

For d = c the cubic is (X+1)(X²+c), so a four-element fiber corresponds to the unique nonzero trace-zero element with square c. Otherwise the four-element fiber gives two distinct trace-zero roots u,v. They determine the trace-one third root w = 1+u+v and the coefficients c = uvw and d = uv+uw+vw. Thus the four-element fibers correspond to single elements and two-element subsets of the nonzero trace-zero set.

That set has h = q/2−1 elements, so ω₄ = h + choose(h,2). Every input and every nonzero difference determine one output difference. This gives 2ω₂ + 4ω₄ = (q−1)q. Counting the ordered difference pairs gives ω₀.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.fiberSize`
- Truth anchor: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.inversePlusFifth`
- Truth anchor: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.multiplicity`
- Truth anchor: `D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result`
