using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle;

internal sealed class OddLexCycleThresholdDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/banerjee2026oddlex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum is nΔ(G)+4 when the base has an edge, five for an edgeless triangle product, and four for an edgeless product with larger odd cycles.",
        H("Exact AVD total coloring thresholds for odd-cycle fibers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lex-cycle-maxdegree-of-three-le"),
                DeclarationHandle.Create(Owner + "lex_cycle_maxDegree_of_three_le"),
                H("Maximum degree of the cycle product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a nonempty finite simple base G and n ≥ 3, the product maximum degree is nΔ(G)+2. Internal neighbors contribute two and external neighbors contribute n per base neighbor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lex-odd-cycle-registered"),
                DeclarationHandle.Create(Owner + "lex_odd_cycle_registered"),
                H("Exact palette thresholds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let G be a nonempty finite simple bipartite graph. For every odd n ≥ 3 and every natural q, its product G ◦ C_n admits an AVD total coloring with palette Fin q exactly when q is at least the following threshold. It is nΔ(G)+4 = Δ(G ◦ C_n)+2 if G has an edge, five for an edgeless base and n = 3, and four for an edgeless base and odd n ≥ 5.")),
                    Paragraph(Text("The edgeless product is a disjoint union of cycle fibers. Restricting to one fiber and repeating a coloring in every fiber preserve the color sets. At n = 3 the three edge colors are distinct. At most one vertex color can lie outside them with a four-color palette. At least two vertices therefore have the same incident color set, consisting of all three edge colors. A five-color witness has vertex colors (4,5,1) and forward-edge colors (1,2,3). The four-color cycle template attains the lower bound for every larger odd n."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("banerjee-geetha-somasundaram-2026-odd-lexicographic-cycle"),
                    ResolutionKind.Proved))),
        []));
}
