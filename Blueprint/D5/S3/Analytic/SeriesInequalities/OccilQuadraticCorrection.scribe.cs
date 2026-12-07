using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.SeriesInequalities;

internal sealed class OccilQuadraticCorrectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SeriesInequalities/OccilQuadraticCorrection.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AnalyticClosure/occil2026bernreq");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a centered quadratic, the maximum-error and midpoint-error Bernstein corrections agree at every positive scale.",
        H("Exact Bernstein Corrections for Centered Quadratics"),
        Blocks(
            Entry("quadratic", "The centered quadratic",
                "Write f(x) = b + a(x − 1/2)². If a and b are positive and b + a/4 ≤ 1, then f is convex, takes values in (0,1] on [0,1], and is symmetric about 1/2.",
                DescribeRole.Definition),
            Entry("corrected", "The midpoint correction",
                "From the Bernstein sample polynomial B(n,f), subtract the constant |B(n,f)(1/2) − f(1/2)|. The normalized basis is binom(n,j) Xʲ(1−X)ⁿ⁻ʲ for j = 0,…,n.",
                DescribeRole.Definition),
            Entry("quadratic_corrections", "Exact correction, convergence, and increment",
                "The first and second factorial moments give B(n,f)(x) − f(x) = a x(1−x)/n for every positive n. "
                + "On [0,1] this error is nonnegative and attains its maximum a/(4n) at 1/2. "
                + "Both recipes therefore give gₙ(x) = b + a(1−1/n)(x−1/2)². "
                + "The gap f(x) − gₙ(x) lies between 0 and a/(4n) throughout [0,1], so convergence from below is uniform. "
                + "The increment g₂ₙ − gₙ equals a(X−1/2)²/(2n). For every d ≥ 2, the moment identities give "
                + "the normalized coefficient at index j as (a/(2n))(1/4 − j/d + j(j−1)/(d(d−1))). "
                + "At the midpoint the increment is zero and every normalized basis element is strictly positive. "
                + "A representation with nonnegative coefficients would then have every coefficient zero, which contradicts the increment's strictly positive value at 0. In particular every representation at d ≥ 2 has a negative coefficient.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("occil-quadratic-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
