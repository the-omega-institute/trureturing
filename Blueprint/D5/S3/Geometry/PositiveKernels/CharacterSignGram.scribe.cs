using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.PositiveKernels;

internal sealed class CharacterSignGramDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/PositiveKernels/CharacterSignGram.";

    private static DocumentBlock Result(string id, string name, string title, params string[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(text.Select(paragraph => Paragraph(Text(paragraph))).ToArray()),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do the weighted readings give a zero, an exact sample rank or a separating kernel?",
        H("Gram kernels from a rational phase and a sign"),
        Blocks(
            Describe.Lean(DescribeId.Create("def-character-sign-kernel"),
                DeclarationHandle.Create(Owner + "kernel"), H("The weighted overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let G carry a subtraction operation. The phase χ takes "
                    + "values in the unitary group of the rational quadratic algebra with J² = −q, "
                    + "and σ is rational-valued. The overlap K(x, y) is "
                    + "(1 + w Re χ(x − y) + (1 − w) σ(x − y))/2 for rational weight w."))),
                DescribeRole.Definition),
            Result("thm-character-sign-product-zero", "kernel_eq_zero_iff",
                "Zero overlap without cancellation",
                "Write A = w(1 + Re χ(x − y)) and B = (1 − w)(1 + σ(x − y)). "
                + "When AB ≥ 0 or A² ≠ B², the overlap is zero exactly when each reading with nonzero "
                + "coefficient equals −1. A zero gives B = −A, so the two squares agree. The remaining inequality AB ≥ 0 "
                + "forces A = B = 0, including at both endpoints."),
            Result("thm-character-sign-weighted-rank", "rank_eq_finrank_activeFeatures",
                "Exact rank from a weighted subtraction identity",
                "It suffices to identify the weighted sum of the two difference readings on the "
                + "sample with the diagonal feature pairing. The two readings need only satisfy this "
                + "single equality together. The rank equals the dimension of the realized image "
                + "less its restricted radical. If the weights of the nonzero feature columns are "
                + "nonnegative, the rank is the dimension of their active span."),
            Result("thm-character-sign-weighted-sample", "kernel_gram",
                "The weighted sample and its signed form",
                "Under the same weighted identity the finite Gram matrix has rank at most the rank of its diagonal weight matrix D. "
                + "It is positive semidefinite exactly when the signed feature form is nonnegative "
                + "on the realized sample image. Nonnegative weights on all nonzero feature columns suffice."),
            Result("thm-character-sign-weighted-separation", "isGramKernel_iff",
                "Normalization and separation under a weighted subtraction law",
                "For weights between zero and one, assume the quadratic parameter is nonnegative "
                + "where the active imaginary coordinate is nonzero. Under the weighted identity "
                + "on every pair, the sign at zero must be normalized when active, and only the "
                + "identity displacement may have every active reading equal to one. These "
                + "two conditions characterize a separating Gram kernel of rank at most four."),
            Result("thm-character-sign-span", "isGramKernel_iff_span",
                "The whole-carrier criterion with signed weights",
                "For arbitrary rational weights and the weighted identity on all pairs, test the "
                + "diagonal form on the actual real span of the four feature coordinates. "
                + "Nonnegativity on this span is equivalent to positivity on every finite sample. "
                + "Together with normalization at zero, a lower overlap bound of −1, and trivial "
                + "null distance from the identity displacement, it characterizes a separating "
                + "Gram kernel of rank at most four."),
            Result("thm-character-sign-zero", "kernel_eq_zero_iff_of_active_bounds", "Which displacements give zero?",
                "Take 0 ≤ w ≤ 1 and fix d = x − y. Require −1 ≤ Re χ(d) when w > 0 and "
                + "−1 ≤ σ(d) when w < 1. Twice the overlap is w(1 + Re χ(d)) + "
                + "(1 − w)(1 + σ(d)). The active summands are nonnegative, so K(x, y) = 0 "
                + "exactly when every positively weighted reading is −1. At w = 0 only "
                + "the sign test remains. At w = 1 only the real-part test remains.",
                "The unitary equation a² + qb² = 1 gives the phase lower bound for q ≥ 0 "
                + "and also when b = 0. For q > 0 the condition a = −1 forces b = 0. "
                + "At q = 0 the real part can be −1 with nonzero imaginary coordinate.",
                "On C₂ × C₂ let the phase read the first coordinate and the sign the second. "
                + "At w = 1/2 the displacement (1, 0) has phase −1 and sign +1, so its overlap "
                + "is 1/2. At (1, 1) both readings are −1 and the overlap is zero."),
            Result("thm-character-sign-active-rank", "rank_eq_finrank_activeFeatures_of_subtraction",
                "Exact rank on a finite sample",
                "Let v be a finite sample. Form the real matrix F with rows indexed by sample "
                + "points and columns given by the sampled functions 1, Re χ, Im χ and σ. "
                + "The diagonal matrix D has entries 1/2, w/2, qw/2 and (1 − w)/2 in that order. "
                + "For w ≠ 0 require Re χ(vᵢ − vⱼ) = Re(χ(vᵢ)/χ(vⱼ)) "
                + "on sampled pairs. For w ≠ 1 require σ(vᵢ − vⱼ) = σ(vᵢ)σ(vⱼ) "
                + "on those pairs. For χ(vᵢ) = aᵢ + bᵢJ the quotient has real part "
                + "aᵢaⱼ + qbᵢbⱼ. These laws give M = F D Fᵀ for the real sample matrix M.",
                "Let U be the image of Fᵀ acting on vectors of sample coefficients. "
                + "Let R consist of y in U with zᵀDy = 0 for every z in U. "
                + "For every rational w and q under the sampled laws, the rank of M is "
                + "dim U − dim R. The map F D restricted to U has image equal to the image "
                + "of M and kernel R.",
                "If each nonzero sampled column has a nonnegative coefficient, the rank also "
                + "equals the dimension of the span of the sampled columns with nonzero "
                + "coefficient and nonzero column. Scale each column by the square root of "
                + "its coefficient to obtain a factor B with M = BBᵀ. The rank of BBᵀ equals "
                + "the rank of B, and the scalings on the active columns are invertible.",
                "At w = 0 on C₂ with parity sign, repeating one point gives rank one, "
                + "while sampling distinct points gives rank two. At w = 1 the sign coefficient "
                + "vanishes and at q = 0 the imaginary coefficient vanishes. At q = −1 "
                + "and w = 1/2 a constant phase equal to 1 on the two cyclic inputs (0, 0) "
                + "and (3, 0) has zero imaginary column with coefficient −1/4. The constant "
                + "and parity columns give rank two."),
            Result("thm-character-sign-gram", "kernel_gram_of_subtraction", "Positivity and the rank-four bound",
                "The same two sampled laws bound the sample rank by the rank of D for every rational w and q. "
                + "Multiplication on either side cannot increase rank. At w = 0 at most two diagonal weights survive, and at w = 1 at most three survive. "
                + "This applies to repeated points and to the empty sample. Five repeats of "
                + "a point with unit self-overlap give an all-ones matrix of rank one.",
                "The matrix M is positive semidefinite exactly when yᵀDy ≥ 0 for every y in U. "
                + "Each quadratic value xᵀMx is the restricted value at y = Fᵀx, and every y "
                + "in U occurs this way. Nonnegative coefficients on nonzero sampled columns "
                + "suffice, since the quadratic value is then a sum of nonnegative terms. "
                + "A zero sampled column puts no restriction on its coefficient.",
                "With the order-six phase at q = 3, cyclic parity and the sample (0, 0), "
                + "(1, 0), weight 4/3 gives an all-ones matrix of rank one. The active columns "
                + "span dimension two and the restricted form has a one-dimensional radical. "
                + "The matrix is positive semidefinite despite the negative parity coefficient. "
                + "At weight two, the sample vector (1, −1) gives quadratic value −1."),
            Result("thm-character-sign-separation", "isGramKernel_iff_of_subtraction",
                "When does the overlap give a separating Gram kernel?",
                "Let G be an additive group and take 0 ≤ w ≤ 1. For w > 0 require "
                + "Re χ(x − y) = Re(χ(x)/χ(y)) for all x and y. In this case require "
                + "q ≥ 0 whenever some g has Im χ(g) ≠ 0. If the entire imaginary "
                + "coordinate vanishes, q can be any rational. For w < 1 require the sign "
                + "subtraction law for all pairs. The rank-four Gram certificate holds exactly "
                + "when σ(0) = 1 if w < 1 and the only g with all positively weighted "
                + "readings equal to 1 is g = 0.",
                "The real-part law at (0, 0) gives Re χ(0) = 1. The support condition and "
                + "the unitary equation give |Re χ(g)| ≤ 1. The sign law at equal arguments "
                + "gives σ(g)² = σ(0), so active sign normalization makes its values ±1. "
                + "These bounds put K in [0, 1], and K(x, y) = 1 holds exactly when all the "
                + "active readings at x − y are 1. The certificate gives the identity test at "
                + "(g, 0) in the reverse direction. Simultaneous right addition preserves the "
                + "displacement. The sampled factorization gives symmetry, positivity and rank "
                + "at most four, since the support condition ensures nonnegative coefficients "
                + "on the nonzero sampled columns.",
                "At w = 0 the sign alone supplies normalization and separation. At w = 1 "
                + "the sign is arbitrary. A zero sign obeys the subtraction law and fails "
                + "normalization at positive sign weight. On C₂ × C₂ at w = 1/2 parity "
                + "excludes (0, 1) from the identity test.",
                "On C₂ at q = 0 and w = 1, take χ(0) = 1 + J and χ(1) = −1 + J. "
                + "The real-part law holds and the kernel is the identity matrix, while "
                + "the full quotient law fails at (0, 0). A faithful phase at q = 0 can "
                + "also have real part constantly one, so the identity test uses the real "
                + "reading. At q = −1 and w = 1 the parity phase χ = ±1 has identically "
                + "zero imaginary coordinate and gives the same separating kernel."),
            Paragraph(Text("On C₆ × ℤ, the order-six rotation and an infinite-order lag rotation "
                + "give a faithful phase and cyclic parity gives the sign. At (3, 0) both "
                + "readings are −1. For 0 < t < 1 the rational conic branches "
                + "t(2 − t) = 3r² and 1 − t² = 3s² give the weights 1/(2 − t) and 1/(1 + t), "
                + "respectively. Each gives K(0, g) = t and K(0, h) = K(g, h) = 1/2, "
                + "with the same antipode zero and a rank-four certificate on the carrier.")),
            Paragraph(Text("For the first four cyclic points at zero lag the determinant is "
                + "27w²(1 − w)/16. Both conic weights are interior, so both realizations "
                + "attain rank four on that fixed sample. The endpoint ranks on it are two "
                + "at w = 0 and three at w = 1.")),
            Paragraph(Text("First-freeze strengthening "
                + "https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7252548489")),
            Paragraph(Text("Closed-interval and sampled-column calculations "
                + "https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7251708168")),
            Paragraph(Text("Conic realization and finite-sample attainment "
                + "https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7251708501"))),
        []));
}
