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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-cut"), DeclarationHandle.Create(Owner + "ordinary_cut_existsUnique"),
                H("One cut in each ordinary residual cycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each residual factor of a cycle at an offset other than one half " +
                    "meets that cycle's selected matching in exactly one edge."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lap-cuts"), DeclarationHandle.Create(Owner + "cutMatching_lap_iff"),
                H("Cut membership in lap coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A residual lap edge is cut precisely at row position zero " +
                    "when its source column is among the cuts for its offset."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-cut-laps"), DeclarationHandle.Create(Owner + "half_cut_lap_iff"),
                H("Exceptional laps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The half-offset displacement is one quarter per lap. At the selected " +
                    "transition, the cuts occur on laps minus two, minus one and zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-cut-indices"), DeclarationHandle.Create(Owner + "half_cut_cycle_iff"),
                H("Exceptional cyclic indices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If n is the column order and m is the row order, the three source " +
                    "indices in the cyclic order based at column zero are (n−2)m, (n−1)m and zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("segment-parities"), DeclarationHandle.Create(Owner + "cut_segment_parities"),
                H("Even lengths after cutting"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One cut leaves nm−1 edges. Starting at the minus-half cut, the two short " +
                    "segments each have m−1 edges and the wrapping segment has (n−2)m−1 edges. " +
                    "All four lengths are even for odd m and n."))),
                DescribeRole.Theorem))));
}
