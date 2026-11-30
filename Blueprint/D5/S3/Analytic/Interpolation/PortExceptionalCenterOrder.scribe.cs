using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class PortExceptionalCenterOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Interpolation/PortExceptionalCenterOrder";
    private const string Digest =
        "Laguerre factorization and fifth-order resolvent separation for matched port heat.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral")),
        H("Exceptional centers for matched port heat"),
        Blocks(
            Paragraph(Text("Fix a > 0 and z ≥ 0 and take the Laguerre sample times at center a+z. "
                + "For 0 < ε < a/18, two complete unit-mass triangles have positive conductances "
                + "and agree at both positive sample times and at time zero. Their centered port "
                + "resolvent gap has exact fifth order as ε decreases to zero.")),
            new DocumentBlock.Section(H("The Laplace numerator and its Laguerre factor"), Blocks(
                Theorem("polynomial-laplace", "polynomial_laplace_eq",
                    "A factorial numerator for the Laplace integral",
                    "Let n be a nonnegative integer and let P be a real polynomial of degree at most n+1 "
                    + "with P(0) = 0. Write P(t) = ∑ from j=1 to n+1 of pⱼ t^j. For s > 0, the integral "
                    + "of exp(−st) P(t) over t > 0 equals N(s)/s^(n+2), where "
                    + "N(s) = ∑ from j=1 to n+1 of pⱼ j! s^(n+1−j). Integrating each monomial gives "
                    + "j!/s^(j+1)."),
                Theorem("laplace-multiplicity", "factorialLaplacePolynomial_rootMultiplicity_le",
                    "A bound on the multiplicity",
                    "If p_(n+1) ≠ 0, then N(0) = (n+1)! p_(n+1) is nonzero. Since N has degree "
                    + "at most n, its multiplicity at any real point is at most n, with multiplicity zero "
                    + "where N is nonzero."),
                Theorem("laplace-factor", "laplace_factor_at_root",
                    "The Laplace integral has a nonzero cofactor",
                    "For any nonzero numerator N and b > 0, let k be the multiplicity of N at b. "
                    + "On s > 0 the integral factors as (s−b)^k G(s). The function G is continuous "
                    + "at b and G(b) ≠ 0 because the quotient of N by (s−b)^k is nonzero there and "
                    + "s^(n+2) stays positive."),
                Theorem("laguerre-numerator", "factorialLaplacePolynomial_laguerre",
                    "The Laguerre numerator is a pure power",
                    "For any n ≥ 0 and real c, take P(t) = t L_n^(1)(ct), where the coefficient "
                    + "of t^(k+1) is binom(n+1,k+1)(−c)^k/k! for 0 ≤ k ≤ n. Multiplying each "
                    + "coefficient by (k+1)! makes the reversed coefficient sum the binomial "
                    + "expansion of N(s) = (n+1)(s−c)^n."),
                Theorem("laguerre-integral", "laplace_weighted_laguerre",
                    "An exact Laguerre Laplace factorization",
                    "For s > 0 the integral of exp(−st) t L_n^(1)(ct) over t > 0 equals "
                    + "(n+1)(s−c)^n/s^(n+2). At c > 0 its multiplicity is therefore exactly n. "
                    + "This includes the nonvanishing case n = 0."),
                Theorem("laguerre-multiplicity", "laguerre_exceptional_multiplicity",
                    "The numerator multiplicity at the prescribed center",
                    "The numerator (n+1)(s−c)^n has multiplicity n at c for every real c."),
                Theorem("scaled-positive-times", "scaled_sample_times_ordered",
                    "Two ordered positive Laguerre times",
                    "For c > 0, the two sample times are (3−√3)/c and (3+√3)/c in strictly "
                    + "increasing positive order."),
                Theorem("cubic-laplace", "cubic_sample_laplace",
                    "The monic cubic for the two samples",
                    "With those two times t₁ and t₂, the monic polynomial P(t) = t(t−t₁)(t−t₂) "
                    + "equals (2/c²)t L_2^(1)(ct). Its Laplace integral is "
                    + "6(s−c)²/(c²s⁴) for every s > 0."))),
            new DocumentBlock.Section(H("The physical fifth-order triangle"), Blocks(
                Paragraph(Text("Fix a > 0, z ≥ 0 and b = a+z. Set t₁ = (3−√3)/b, t₂ = (3+√3)/b, "
                    + "x = exp(−εt₁) and y = exp(−εt₂). The polynomial (Y−1)(Y−x)(Y−y) has "
                    + "odd coefficients x+y+xy and 1, and even coefficients −xy and −(1+x+y). "
                    + "Divide the magnitudes by (1+x)(1+y). This gives a plus probability law on "
                    + "a+ε and a+3ε and a minus probability law on a and a+2ε, with the stated "
                    + "coefficient order within each law.")),
                Paragraph(Text("On the vertices 0, 1 and 2, use the stationary unit vector "
                    + "(1,1,1)/√3 and an orthonormal frame of its complement. At port 0 the "
                    + "complement has squared projection length 2/3. Rotate its two eigenvectors "
                    + "so their squared port overlaps are 2/3 times the two probabilities of the "
                    + "chosen law. Conjugating the diagonal matrix of rates back to vertex coordinates "
                    + "gives the unit-mass stiffness K.")),
                Theorem("positive-triangles", "exceptional_network_physical",
                    "Both stiffnesses have strictly positive conductances",
                    "For 0 < ε and 18ε < a, each K is symmetric, has zero row sums and has "
                    + "strictly negative off-diagonal entries. The conductance between different "
                    + "vertices i and j is −Kᵢⱼ. The reference stiffness is a times the projection "
                    + "onto the stationary vector's orthogonal complement, with off-diagonal entry −a/3. "
                    + "Its common edge conductance a/3 is fixed by a. Each actual edge conductance "
                    + "depends on the chosen law and spacing. The two rate perturbations contribute "
                    + "at most 3ε each to an off-diagonal entry, so their sum cannot cancel the "
                    + "negative reference entry."),
                Theorem("centered-inverse", "triangle_inverse_is_centered",
                    "The inverse takes values in the centered subspace",
                    "Let P₀ be the orthogonal projection off the stationary vector. For every "
                    + "probability parameter p in [0,1], the inverse defined spectrally using zero "
                    + "on the stationary mode and reciprocal shifted rates on the other two modes "
                    + "satisfies P₀ C = C."),
                Theorem("shifted-inverse", "exceptional_inverse_identity",
                    "The inverse solves the shifted stiffness equation",
                    "For a > 0, z ≥ 0 and ε > 0, the matrix C for either triangle satisfies "
                    + "(K+zI) C = P₀. Its entry C₀₀ is the centered port resolvent. In particular "
                    + "the formula at z = 0 is the centered inverse of K."),
                Theorem("matched-heat", "exceptional_heat_samples",
                    "The physical port temperatures agree at the three sample times",
                    "The temperature at vertex 0 after a unit impulse there is the 00 entry of "
                    + "exp(−tK). The stationary terms agree. The difference of the remaining "
                    + "terms is 2/3 times exp(−at)(Y−1)(Y−x)(Y−y)/[(1+x)(1+y)] at "
                    + "Y = exp(−εt), which vanishes at 0, t₁ and t₂. For the positive-conductance "
                    + "pair take a > 0 and 0 < ε < a/18. The sample times t₁ and t₂ are "
                    + "positive and ordered when b > 0."),
                Theorem("scalar-fifth-order", "exceptionalScalarGap_fifth",
                    "The scalar reciprocal gap has exact fifth order",
                    "For every b > 0, take the two Laguerre times scaled by b and form the "
                    + "odd-minus-even reciprocal sum at b+jε with the normalized coefficients. "
                    + "Its quotient by ε⁵ tends to −15/(4b⁶) from positive ε. Clearing denominators "
                    + "and using the cubic expansion of each exponential gives the limit at b = 1. "
                    + "Rescaling ε by b then gives the factor b^(−6)."),
                Theorem("physical-fifth-order", "exceptional_physical_gap_fifth",
                    "The centered port resolvent has exact fifth order",
                    "At b = a+z > 0, the quotient of the odd-minus-even 00 entry difference by ε⁵ "
                    + "tends to −5/(2b⁶) as ε decreases to zero. The physical port weight 2/3 "
                    + "multiplies the scalar limit. At z = 0 and a > 0, the coefficient of "
                    + "ε⁵ in the centered DC gap is −5/(2a⁶). For a > 0 and z ≥ 0, both "
                    + "triangles have positive conductances throughout 0 < ε < a/18. The "
                    + "nonzero coefficient gives distinct resolvents for sufficiently small ε."))),
            new DocumentBlock.Section(H("Exact order for the arithmetic pole family"), Blocks(
                Paragraph(Text("The following extends the order calculation by an ordinary "
                    + "mathematical argument. The declarations above establish the general Laplace "
                    + "factorization and the physical fifth-order triangle.")),
                Paragraph(Text("Let p ≥ 1 be the number of labelled ports and q ≥ 1 the number "
                    + "of hidden vertices. Put d = 2q−1 and choose 0 = t₀ < t₁ < ⋯ < t_(d−1). "
                    + "At positive spacing ε, expand Qε(Y) = ∏ᵢ(Y−exp(−εtᵢ)) = ∑ⱼ hⱼY^j. "
                    + "The coefficients alternate in sign, with positive entries at odd indices. "
                    + "Since Qε(1) = 0, the odd coefficients and the magnitudes of the even "
                    + "coefficients have the same sum Aε = ∏ᵢ(1+exp(−εtᵢ))/2. They give two "
                    + "q-atom probability laws at the corresponding rates a+jε after division by Aε. "
                    + "Their heat difference is exp(−at) Qε(exp(−εt))/Aε, so their sampled heat "
                    + "agrees at all chosen times.")),
                Paragraph(Text("For arbitrary prescribed positive masses, let D be the diagonal "
                    + "matrix of their square roots, u = D1/‖D1‖, P₀ = I−uuᵀ and J the port "
                    + "insertion. The operator G = JᵀP₀J is positive definite because u has a "
                    + "nonzero hidden component. The isometry V = P₀JG^(−1/2) maps into the "
                    + "centered subspace. Choose a unit eigenvector w of G with eigenvalue g > 0. "
                    + "The span of Vw together with the centered orthogonal complement of the image "
                    + "of V is q-dimensional. Choose the varying orthonormal eigenbasis there so "
                    + "that its squared overlaps with Vw are the probabilities of each law. The "
                    + "other p−1 positive modes are common and can be assigned rates in [a,a+dε].")),
                Paragraph(Text("Both normalized stiffnesses L then differ from aP₀ in operator "
                    + "norm by at most dε. Since each off-diagonal entry of aP₀ is −a uᵢuⱼ, "
                    + "the bound dε < (a/2) min_(i<j) uᵢuⱼ gives strictly negative off-diagonal "
                    + "entries for both L and positive conductances for K = DLD, with K1 = 0. "
                    + "The physical port insertion is D⁻¹J. With v = D_B⁻¹w for the port block D_B "
                    + "of D, the full heat difference is the scalar heat difference times g vvᵀ. "
                    + "The centered resolvent difference is g vvᵀ times the scalar reciprocal gap "
                    + "r(ε,b) = ∑ⱼ hⱼ/[Aε(b+jε)]. At z > 0 the common stationary pole cancels "
                    + "from the full resolvent difference as well. At z = 0 the readout is centered.")),
                Paragraph(Text("Fix a > 0 and z ≥ 0, with b = a+z. Put P(t) = ∏ᵢ(t−tᵢ) and "
                    + "I(s) = ∫₀^∞ exp(−st) P(t) dt. Let k be the multiplicity of I at b, taking "
                    + "k = 0 when I(b) ≠ 0. If S_d is the sum of d independent uniform [0,1] "
                    + "variables, the scalar gap has exact order d+k with leading coefficient "
                    + "(−1)^d 2^(1−d) E[S_d^k] I^(k)(b)/k!. The fixed nonzero matrix "
                    + "g vvᵀ preserves the order of the physical gap.")),
                Paragraph(Text("To see the coefficient, write sinhc(x) = sinh(x)/x with value "
                    + "1 at zero. Factoring each exponential difference gives "
                    + "Qε(exp(−εt))/Aε = (−1)^d 2^(1−d) ε^d P(t) F(ε,t), where "
                    + "F(ε,t) = exp(−dεt/2) ∏ᵢ sinhc(ε(t−tᵢ)/2)/∏ᵢ cosh(εtᵢ/2). "
                    + "The ε^j coefficient of F is a polynomial in t of degree at most j. Its "
                    + "top coefficient is the x^j coefficient of ((1−exp(−x))/x)^d = E[exp(−x S_d)], "
                    + "namely (−1)^j E[S_d^j]/j!.")),
                Paragraph(Text("Integrating the heat difference against exp(−zt) gives r(ε,b). "
                    + "For ε near zero, the differentiated integrands are bounded by a polynomial "
                    + "in t times exp(−(b−d|ε|)t), up to a constant. Thus the coefficients can "
                    + "be integrated term by term. The integral of t^j exp(−bt)P(t) is "
                    + "(−1)^j I^(j)(b). All coefficients below k after the factor ε^d vanish, "
                    + "and the two signs at degree k cancel. The moment E[S_d^k] is positive "
                    + "and I^(k)(b) is nonzero.")),
                Paragraph(Text("The numerator s^(d+1)I(s) has degree d−1 because the coefficient "
                    + "of t in P is nonzero. Its constant term is d! because P is monic. Thus "
                    + "0 ≤ k ≤ d−1 and the order lies between 2q−1 and 4q−3. The upper bound "
                    + "is sharp over schedules of this arithmetic family for every q ≥ 1. At "
                    + "any chosen center c > 0 take the d−1 positive zeros of L_(d−1)^(1)(ct) "
                    + "as sample times. They are simple by orthogonality for the positive "
                    + "Laguerre weight. The monic P is (−1)^(d−1)(d−1)! c^(1−d) times "
                    + "t L_(d−1)^(1)(ct), so I(s) = d!(s−c)^(d−1)/(c^(d−1)s^(d+1)) "
                    + "since d is odd. This realizes the maximum at any prescribed physical "
                    + "pair a > 0, z ≥ 0 by taking c = a+z. Every c > 0 can occur at DC "
                    + "or at an interior shift by choosing a accordingly.")),
                Paragraph(Text("With the sample schedule and a fixed, let b₀ be an exceptional "
                    + "center. Putting b = b₀+ξε replaces E[S_d^k] by E[(ξ+S_d)^k] in the "
                    + "limit at b₀, uniformly for bounded ξ. "
                    + "This follows by inserting exp(−ξεt) in the same integral. The positive "
                    + "even moments exclude crossings on each such scaled interval for sufficiently "
                    + "small ε. For odd k, the moment is strictly increasing and has a simple zero "
                    + "at −d/2 by symmetry. The analytic quotient after removing ε^(d+k) gives "
                    + "a locally unique crossing at b = b₀−dε/2+O(ε²). It is physical if "
                    + "b₀−a > 0. At b₀ = a it lies at negative shift, and the fixed DC order "
                    + "remains d+k.")),
                Paragraph(Text("For q = 1 the positive schedule is empty and the scalar gap is "
                    + "−ε/[b(b+ε)], of order one. For q = 2 with times 1 and 4 the scalar gap "
                    + "has order four at b = 1 and b = 3/2, with coefficients 3/4 and −4/27, "
                    + "respectively. The q = 2 Laguerre times give order five and coefficient "
                    + "−15/(4b⁶). For q = 3 the positive sample times are the four roots of "
                    + "t⁴−20t³/b+120t²/b²−240t/b³+120/b⁴. They give order nine with scalar "
                    + "coefficient −1655/(4b¹⁰). In the two-port, three-hidden-vertex example "
                    + "with unit masses, a = z = 1 and w = (1,−1)/√2, the leading coefficient "
                    + "of the physical matrix gap is −(1655/4096) wwᵀ. Both networks have positive "
                    + "conductances for 0 < ε < 1/50.")))))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
