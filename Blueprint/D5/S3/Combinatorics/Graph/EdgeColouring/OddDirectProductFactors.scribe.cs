using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class OddDirectProductFactorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd complete graph direct product splits into base matchings and residual Hamilton cycles.",
        H("Factors of odd complete graph direct products"),
        Blocks(
            Describe.Lean(DescribeId.Create("column-witness"), DeclarationHandle.Create(Owner + "columnWitness"),
                H("Column permutations at all odd orders"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The column permutation is the corresponding exceptional witness at " +
                    "order five or seven and the uniform witness from order nine onward."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("distinguished-offset"), DeclarationHandle.Create(Owner + "columnWitness_half"),
                H("Distinguished column offset"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the distinguished input and output by four gives two and three, " +
                    "respectively, in all three cases of the column permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("offsets"), DeclarationHandle.Create(Owner + "offsets"),
                H("Offset bijection at each transition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rotate each Walecki row cycle to start at its antipodal transition. " +
                    "The successive base shifts are 1, 1, −2, then 1 and −1 in pairs. Each shift is a " +
                    "unit modulo the odd column order. After permuting the residual labels at just the " +
                    "second transition, multiplication by the shift carries the base and residual labels " +
                    "bijectively to the nonzero column offsets."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("base-offset"), DeclarationHandle.Create(Owner + "offsets_base"),
                H("Base offset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base label uses the shift itself."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residual-offset"), DeclarationHandle.Create(Owner + "offsets_residual"),
                H("Residual offset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A residual label contributes its product with the base shift. " +
                    "The second transition uses the permuted label in this product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-index"), DeclarationHandle.Create(Owner + "edgeEquiv"),
                H("Exact edge indexing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unordered row pair determines its unique Walecki transition and thus " +
                    "an orientation of the product edge. The source column and oriented nonzero offset " +
                    "then determine the remaining indices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("subgraphs"), DeclarationHandle.Create(Owner + "factorGraph_le"),
                H("Factor subgraphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every factor edge is an actual edge of the direct product."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-partition"), DeclarationHandle.Create(Owner + "edge_existsUnique_factor"),
                H("Unique factor of every edge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All base labels give one factor. Each residual factor has its own row cycle " +
                    "and residual label. The edge indexing determines exactly one of these labels for every edge."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base-neighbors"), DeclarationHandle.Create(Owner + "base_existsUnique_neighbor"),
                H("One base neighbor in each other row"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unique oriented transition between two rows gives a " +
                    "column translation from the source row to the target row and its inverse in the other direction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lap-vertices"), DeclarationHandle.Create(Owner + "lapVertices_apply"),
                H("Column displacement and lap order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base shifts sum to zero. Changing the second transition adds " +
                    "the permuted label minus the original label to each lap. The column at a vertex " +
                    "is its first-lap prefix plus the lap index times this unit. This parametrizes " +
                    "the vertices bijectively at composite odd column orders as well."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lap-step"), DeclarationHandle.Create(Owner + "lapVertices_step"),
                H("Residual successor at the lap boundary"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The residual edge advances the row position. At the closing " +
                    "transition it also increments the lap index."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residual-cycle"), DeclarationHandle.Create(Owner + "residualCycleIso"),
                H("Residual Hamilton cycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Flattening the lap and row position gives the usual cyclic order on " +
                    "the product number of vertices. Its image has exactly the edges of the residual factor."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residual-cycle-edge"), DeclarationHandle.Create(Owner + "residualCycleIso_step"),
                H("Native edge at a cyclic index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The successor edge at a flattened lap index is the native edge " +
                    "with that row transition, residual label and source column."))),
                DescribeRole.Theorem))));
}
