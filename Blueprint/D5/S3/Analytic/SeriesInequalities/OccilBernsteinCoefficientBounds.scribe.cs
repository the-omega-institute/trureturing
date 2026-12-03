using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.SeriesInequalities;

internal sealed class OccilBernsteinCoefficientBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AnalyticClosure/occil2026bernreq");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binomial and hypergeometric variances give sharp pointwise and degree-elevated Bernstein coefficient bounds.",
        H("Sharp Bernstein Approximation Bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("occil-bernstein-uniform-bounds"),
                DeclarationHandle.Create(Prefix + "uniform_bounds"),
                H("Uniform approximation and quadratic equality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let n be a positive integer and M a nonnegative real. On the closed unit interval, let f be convex and have a within-interval derivative f′ with Lipschitz constant M. "
                    + "The usual Bernstein sample polynomial B(n,f) satisfies 0 ≤ B(n,f)(x) − f(x) ≤ M x(1−x)/(2n) at every x in [0,1]. "
                    + "The derivative bound makes Mx²/2 − f(x) convex. Apply finite Jensen to it and to f using the normalized binomial weights, whose sampled mean is x and variance is x(1−x)/n. "
                    + "For c ≥ M/8, the corrected polynomial satisfies 0 ≤ f(x) − (B(n,f)(x) − c/n) ≤ c/n. "
                    + "For every a,b, the quadratic Mx²/2 + ax + b attains the pointwise upper bound, including the endpoint values x = 0 and x = 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("occil-bernstein-coefficient-defect-realization"),
                DeclarationHandle.Create(Prefix + "coefficient_defect_realization"),
                H("Bernstein coefficients of the polynomial difference"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For natural numbers n and d and any real-valued function f on the reals, put m = n+d. "
                    + "In the normalized degree-m Bernstein basis, B(n,f) − B(m,f) is the realization of the "
                    + "coefficient array A(k) = elevate(n,d,i ↦ f(i/n),k) − f(k/m) for 0 ≤ k ≤ m. "
                    + "Degree elevation expresses the first polynomial in this basis and subtraction removes "
                    + "the degree-m sample at k/m. The identity uses Lean's totalized real division at zero degree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("occil-bernstein-coefficient-defect-bounds"),
                DeclarationHandle.Create(Prefix + "coefficient_defect_bounds"),
                H("Sharp bounds for the elevated coefficient defect"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let n and d be natural numbers with n > 0, m = n+d ≥ 2, and 0 ≤ k ≤ m. "
                    + "On [0,1], let f be convex and have a within-interval derivative f′ that is Lipschitz "
                    + "with nonnegative constant M. Then A(k) lies between zero and "
                    + "M/2 times (1/n − 1/m) k(m−k)/(m(m−1)). "
                    + "The normalized hypergeometric weights have mass one. Their first falling-factorial moment "
                    + "gives mean k/m for i/n. Combining it with the second falling-factorial moment gives the "
                    + "variance (1/n − 1/m) k(m−k)/(m(m−1)). Finite Jensen for f and for t ↦ Mt²/2 − f(t) "
                    + "gives the lower and upper bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("occil-bernstein-quadratic-coefficient-defect"),
                DeclarationHandle.Create(Prefix + "quadratic_coefficient_defect"),
                H("Quadratic equality at every elevated index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For n > 0, m = n+d ≥ 2, and 0 ≤ k ≤ m, take q(t) = Mt²/2 + at + b with M ≥ 0 and real a,b. "
                    + "Its elevated coefficient defect equals M/2 times (1/n − 1/m) k(m−k)/(m(m−1)). "
                    + "The mass and first moment cancel the affine terms, and the quadratic term contributes "
                    + "exactly half the curvature times the variance. These quadratics are convex with "
                    + "M-Lipschitz derivative on [0,1], so they attain the upper bound at each index."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("occil-bernstein-sharp-correction"),
                DeclarationHandle.Create(Prefix + "sharp_correction_iff"),
                H("The least uniform correction constant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For positive integers n < m and nonnegative M, the degree-m Bernstein coefficients of "
                    + "(B(m,f) − c/m) − (B(n,f) − c/n) are nonnegative for every convex f with an "
                    + "M-Lipschitz derivative on [0,1] exactly when c is at least "
                    + "M floor(m²/4)/(2m(m−1)). The product k(m−k) attains its maximum floor(m²/4) "
                    + "at k = floor(m/2). A curvature-M quadratic attains the upper defect bound there."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("occil-bernstein-doubling-correction"),
                DeclarationHandle.Create(Prefix + "doubling_sharpCorrectionConstant_le"),
                H("A uniform upper bound for doublings"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every integer n ≥ 2, the sharp constant at degree 2n is Mn/(4(2n−1)), "
                    + "which is at most M/6. The bound supplies coefficientwise nonnegative corrected "
                    + "increments for every such doubling."))),
                DescribeRole.Theorem))));
}
