using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingLayeredUnitFlowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingLayeredUnitFlow", H("Integral observed-layer graph and nonnegative matrix correspondence"), Blocks(
            Paragraph(Text("The one-unit observed layer rows force one distinct selected arc per layer. Interior incidence balance links consecutive states. An ordinary nonnegative exponent matrix is obtained by including the total row and adding it to signed incidence rows; its finite integral fibre is exactly the accepted path indicators.")),
            Describe.Lean(DescribeId.Create("unit-flow-to-path"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.unitFlow_to_path"),
                H("Integral unit flow selects an accepted path"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integral unit flow selects an accepted path on an arbitrary finite layered observed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("path-to-unit-flow"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.path_to_unitFlow"),
                H("Accepted path gives integral unit flow"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Accepted path gives integral unit flow on an arbitrary finite layered observed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unit-flow-iff-path"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.unitFlow_iff_path"),
                H("Exact integral unit-flow correspondence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact integral unit-flow correspondence on an arbitrary finite layered observed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shifted-row-equation"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.shifted_row_equation"),
                H("Nonnegative shifted incidence row equality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegative shifted incidence row equality on an arbitrary finite layered observed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matrix-fiber-iff-unit-flow"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.matrixFiber_iff_unitFlow"),
                H("Exact ordinary nonnegative matrix fibre"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact ordinary nonnegative matrix fibre on an arbitrary finite layered observed graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matrix-fiber-iff-path"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow.matrixFiber_iff_path"),
                H("Exact path correspondence of finite nonnegative matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact path correspondence of finite nonnegative matrix on an arbitrary finite layered observed graph."))), DescribeRole.Theorem)
        )));
}
