using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressedMetricDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At a branch head the core walk chooses uniformly among outgoing strands other than the reverse. The subdivision between branches gives deterministic steps.",
        H("The dart Kemeny metric of the suppressed core"),
        Blocks(
            Describe.Lean(DescribeId.Create("core-transition-stochastic"),
                DeclarationHandle.Create(Prefix + "coreTransition_stochastic"), H("The core transition is doubly stochastic"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original branch degree counts outgoing core darts. Excluding the reverse gives the row normalization. Reversal interchanges incoming and outgoing sums."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-transition-irreducible"),
                DeclarationHandle.Create(Prefix + "coreTransition_irreducible"), H("The core transition is irreducible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Projecting original graph dart steps to strand starts connects the weak support. Balance converts this connectivity into directed reachability."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-crosses-cut"),
                DeclarationHandle.Create(Prefix + "core_crosses_cut"), H("Each nonconstant coloring has a crossing core edge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any branch coloring with two different values, a core edge joins branches with different values. The conclusion uses the chosen representative orientation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-suppressed"),
                DeclarationHandle.Create(Prefix + "dart_kemeny_suppressed"), H("The original dart metric from core lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite connected simple graph of minimum degree at least two with a branch, the uniform first-hit Kemeny constant on its darts plus one half equals the core edge-length quadratic divided by twice the original edge count. The identity uses equations (2.3) and (2.4) of Li, Sun and Yang, arXiv:2612.12817v1, for the graph walk and its metric."))), DescribeRole.Theorem))));
}
