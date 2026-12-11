using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp cyclic labelings at powers of two.",
        H("Sharp cyclic labelings at powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclicadjacency"),
                DeclarationHandle.Create(Module + ".cyclicAdjacency"), H("Adjacency in a fixed cyclic labeling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Pull back a simple graph along the given bijective labeling and take the rational zero-one adjacency matrix."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("poweroftwoclassification"),
                DeclarationHandle.Create(Module + ".PowerOfTwoClassification"), H("Classification at every power of two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exponent is r plus one. At order two the matrix is the adjacency of the complete graph. At higher orders, the parity step sets exist and satisfy the scalar tests."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("directededgepaircount"),
                DeclarationHandle.Create(Module + ".directedEdgePairCount"), H("Directed-edge pair counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a prescribed sum in the product of cyclic label groups, count first directed edges whose complementary summand is also a directed edge. The two orientations of each undirected edge are included."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("labelededgeenergy"),
                DeclarationHandle.Create(Module + ".labeledEdgeEnergy"), H("Source directed-edge additive energy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the squares of the directed-edge pair counts over all prescribed sums."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Module + ".result"), H("Classification of sharp cyclic labelings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every simple graph with an edge and every fixed bijective cyclic labeling at a positive power of two, the literal directed-edge additive energy equals the square of the order times the fourth adjacency trace exactly when the classification holds. Theorem 3.15 of Gupta et al. identifies this equality with sharpness in Definition 3.12. The order-two graph is K₂. The branch for orders with several distinct prime divisors is separate."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gupta-ferguson-2026-sharp-power-two-labelings"),
                    ResolutionKind.Proved)))));
}
