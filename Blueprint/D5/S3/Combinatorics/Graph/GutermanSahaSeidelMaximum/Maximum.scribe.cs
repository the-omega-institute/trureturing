using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum;

internal sealed class GutermanSahaMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/gutermansaha2026seidel");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For real p > 2 the p-Seidel maximum is (n−1) to the p plus n−1. The maximizing graphs are exactly the complete bipartite graphs and the unions of two disjoint cliques, allowing empty parts.",
        H("The maximum of the p-Seidel energy"),
        Blocks(
            Describe.Lean(DescribeId.Create("seidel-p-energy"),
                DeclarationHandle.Create(Prefix + "pEnergy"),
                H("The p-Seidel energy"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a simple graph on Fin n, use the existing real Seidel matrix S = J − I − 2A. Sum the p-th powers of the absolute values of its characteristic roots. The real symmetric spectral theorem supplies n real roots counted with algebraic multiplicity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seidel-signed-switch"),
                DeclarationHandle.Create(Prefix + "IsSignedSwitch"),
                H("Diagonal sign switching"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The Seidel matrix is εD(J−I)D for a real sign ε and a diagonal matrix D whose entries are all in {−1,1}."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seidel-two-part"),
                DeclarationHandle.Create(Prefix + "IsTwoPart"),
                H("The two graph families"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A Boolean function assigns each vertex to one of two possibly empty parts. In the first family, adjacency holds exactly across parts. In the second, adjacency holds exactly for distinct vertices in the same part."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seidel-q-five-one"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Answer to Question 5.1"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n ≥ 2, every real p > 2 and every simple graph G on Fin n, the p-Seidel energy is at most (n−1) to the p plus n−1. Equality is equivalent to diagonal sign switching up to global sign. It is also equivalent to membership in the two graph families. The complete graph attains the bound for each n and p, so this is the maximum in the paper's domain of graphs with at least one edge as well. Intersect the two families with that domain to recover its maximizing graphs.")),
                    Paragraph(Text("Each Seidel row has n−1 entries of absolute value one and diagonal zero. A largest absolute coordinate of a real eigenvector bounds the absolute eigenvalue by n−1. The trace of the square gives second moment n(n−1). The first moment bound 2(n−1) is Haemers' conjectured inequality, proved by Akbari, Einollahzadeh, Karkhaneei and Nematollahi and restated as Guterman and Saha's Theorem 2.1. The proof here uses Einollahzadeh's entrywise trace-norm argument, with positive and negative spectral parts, Gram Cauchy–Schwarz and Schur positivity.")),
                    Paragraph(Text("The strict Hermite moment comparison forces every absolute eigenvalue at equality to be either 1 or n−1. The second moment gives an eigenvalue of absolute value n−1. At a largest coordinate of its eigenvector, equality in the row bound forces all absolute coordinates to agree. Normalizing gives a sign vector, and equality in each row then determines every off-diagonal sign.")),
                    Paragraph(Text("Conversely, conjugation by the diagonal involution D preserves the roots of the characteristic polynomial. The signed matrix ε(J−I) has roots ε(n−1) once and −ε with multiplicity n−1. Its energy therefore equals the bound. Reading adjacency from the off-diagonal entries recovers the two graph families."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("guterman-saha-2026-seidel-energy-maximum"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/KyFanGap/MandalMehatariDasSeidelMinimum"))
        ]));
}
