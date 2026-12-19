using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class RatherAnnulusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For primes p < q and h ≥ 3, let G be the graph of nonzero residues in ℤ/(pʰq) with a nonzero annihilator. Distinct vertices are adjacent exactly when their product is zero. If x ≠ −1 is a complex root of the independence polynomial on all vertices, then ½ < |1 + x| < 2.",
        H("Rather’s annular bound for zero-divisor graph roots"),
        Blocks(Describe.Lean(
            DescribeId.Create("ratherannulus"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.independence_roots_annulus"),
            H("Rather’s annular bound for zero-divisor graph roots"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For primes p < q and h ≥ 3, let G be the graph of nonzero residues in ℤ/(pʰq) with a nonzero annihilator. Distinct vertices are adjacent exactly when their product is zero. If x ≠ −1 is a complex root of the independence polynomial on all vertices, then ½ < |1 + x| < 2.")),
                Paragraph(Text("The counting identity instantiates Theorem 3.4 of arXiv:2606.04789v2 on the native graph. At y = 1 + x the inner estimate factors the least power of y and the outer estimate divides by the greatest. The two exclusions include equality. This proves the annular clause of Remark 3.6."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("rather-2026-remark-3-6-annular-root-bound"),
                ResolutionKind.Proved)))));
}
