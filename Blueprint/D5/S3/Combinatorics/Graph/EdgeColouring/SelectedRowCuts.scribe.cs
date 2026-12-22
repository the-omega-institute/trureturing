using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class SelectedRowCutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A matching between the selected rows determines which edges to cut in the residual cycles.",
        H("Selected-row cuts of the residual cycles"),
        Blocks(
            Describe.Lean(DescribeId.Create("quarter-column"), DeclarationHandle.Create(Owner + "quarterColumn"),
                H("The quarter column"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At odd column order, multiplication by two is invertible. " +
                    "Applying its inverse twice to one gives the quarter column."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("half-offset"), DeclarationHandle.Create(Owner + "halfOffset"),
                H("The half offset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At odd column order at least five, twice the quarter column is a residual " +
                    "offset because it differs from zero and one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cut-target"), DeclarationHandle.Create(Owner + "cutTarget"),
                H("Target column"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Negate the source column and exchange the targets at source columns " +
                    "zero and minus one half."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cut-matching"), DeclarationHandle.Create(Owner + "cutMatching"),
                H("Cuts on the selected pair of rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The matching joins each source column to its prescribed target " +
                    "across the selected antipodal transition."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coverage"), DeclarationHandle.Create(Owner + "cutMatching_coverage"),
                H("Exact matching coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vertex has a unique matching neighbor exactly when it lies on " +
                    "one of the two selected rows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cut-edge"), DeclarationHandle.Create(Owner + "cutEdge"),
                H("Native cut edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unordered cut edge is specified by its column on the source row."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edge-membership"), DeclarationHandle.Create(Owner + "cutMatching_mem_iff"),
                H("Matching edge membership"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The edge set of the matching consists exactly of the native cut edges."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-injective"), DeclarationHandle.Create(Owner + "cutEdge_injective"),
                H("Distinct columns give distinct edges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The source and target rows are distinct, so the native edge recovers the source column."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("avoids-base"), DeclarationHandle.Create(Owner + "cutMatching_disjoint_base"),
                H("Disjointness from the base"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every cut has a residual label because its offset differs from one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factor-intersection"), DeclarationHandle.Create(Owner + "cutMatching_residual_iff"),
                H("Exact residual intersections"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cut belongs only to residual factors of its own row cycle. An ordinary " +
                    "offset d gives the unique source column minus d over two. The half offset gives sources " +
                    "minus one half, minus one quarter and zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("distinct-half-cuts"), DeclarationHandle.Create(Owner + "half_cutEdges_distinct"),
                H("Three distinct cuts at the half offset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three exceptional source columns give pairwise distinct native edges."))),
                DescribeRole.Theorem))));
}
