using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes.ProductMarks;

internal sealed class CircuitParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact nonuniform mark bound for the weighted Walsh circuit",
        H("Exact nonuniform mark bound for the weighted Walsh circuit"), Blocks(
            Describe.Lean(DescribeId.Create("actual-product-weighted-circuit-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_product_weighted_circuit_cap"),
                H("Nonuniform product-prior cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conditioned ranks are related by actual upward transport. The literal unequal physical shifts put the contributing same-parity records in an antichain. Under arbitrary independent odds this replaces the uniform rank count with the largest eligible rank coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-rank-coefficient-attained"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_rank_coefficient_attained"),
                H("An exact centered experiment attains the chosen rank coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal physical weights center an eligible rank at zero without changing the independent odds. Other ranks have zero response, so choosing the maximum coefficient saturates the bound."))), DescribeRole.Theorem))));
}
