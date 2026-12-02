using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SecondZagreb;

internal sealed class ExteriorExclusionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/SecondZagreb/ExteriorExclusion.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/wangnewtonwang2026secondzagreb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exclusion of edges disjoint from the spine.", H("Exclusion of edges disjoint from the spine"),
        Blocks(
            Describe.Lean(DescribeId.Create("no-exterior-edges"), DeclarationHandle.Create(Owner + "exists_adj_degree_bounds_exteriorEdges_eq_zero_of_balanced_radius_le"),
                H("An adjacent pair meeting every edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a connected graph of order n and cyclomatic number q ≥ 3, at the stated threshold and at least the balanced radius, an adjacent pair satisfies the degree bounds and there are zero edges disjoint from it."))),
                DescribeRole.Theorem))));
}
