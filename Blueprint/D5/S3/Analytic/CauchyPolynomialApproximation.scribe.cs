using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class CauchyPolynomialApproximationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/CauchyPolynomialApproximation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A boundary norm bound gives a geometric Taylor truncation error and polynomial approximants to the Mellin integrand.",
        H("Cauchy Polynomial Approximation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-taylor-remainder"),
                DeclarationHandle.Create(Prefix + "cauchy_taylor_remainder_le"),
                H("Geometric remainder inside a Cauchy circle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let r > 0 and let f be complex differentiable on the closed disk of radius r "
                        + "about c. Suppose the norm of f on its boundary sphere is at most M. For any "
                        + "natural d, any 0 ≤ q < 1, and any z with |z−c| ≤ qr, the norm of f(z) minus "
                        + "the Cauchy Taylor sum through degree d is at most M q^(d+1)/(1−q).")),
                    Paragraph(Text("The bound for the n-th multilinear coefficient is M/r^n by the Cauchy "
                        + "integral estimate. At z the norm of its evaluation is then at most M q^n. "
                        + "The series represents f(z) since qr < r. Splitting it after degree d and "
                        + "summing the geometric majorant yields the bound. For the classical complex "
                        + "Taylor expansion see NIST DLMF §1.10(i), https://dlmf.nist.gov/1.10#i"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cpow-polynomial-approximation"),
                DeclarationHandle.Create(Prefix + "exists_cpow_polynomial_approximation"),
                H("Polynomial pair for the Mellin integrand"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose f is complex differentiable on the closed unit disk about 3/2 "
                        + "and its boundary norm is at most B. For every natural d and complex s "
                        + "with |s| ≤ A, there exist two real polynomials of degree less than d+1 "
                        + "whose complex combination p(t)+i q(t) approximates f(t)t^(−s−1) throughout "
                        + "[1,2]. The uniform error is B exp((A+1)(log(5/2)+π))·2^(−d).")),
                    Paragraph(Text("On the full disk, the real part is at least 1/2 and the modulus lies "
                        + "between 1/2 and 5/2. The principal logarithm therefore gives a holomorphic "
                        + "power factor with norm bounded by exp((A+1)(log(5/2)+π)). Apply the "
                        + "remainder estimate with radius one and ratio one half, and take the real "
                        + "and imaginary parts of each Taylor coefficient. One bound on |s| works "
                        + "for the entire compact parameter set, while the two polynomials may "
                        + "depend on s. The Mellin block uses d = j. "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/961"))),
                DescribeRole.Theorem))));
}
