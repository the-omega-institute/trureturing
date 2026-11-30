using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.SeriesInequalities;

internal sealed class OccilBernsteinCoefficientBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AnalyticClosure/occil2026bernreq");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The binomial variance gives the sharp pointwise Bernstein error for a convex function with Lipschitz derivative.",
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
                DescribeRole.Theorem))));
}
