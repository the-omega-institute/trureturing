using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class ResidueActionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimal residue degree gives the required irreducible action.",
        H("Irreducible Finite-Field Action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-layer-action"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action"),
                H("Existence of the lifted action"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A scalar of order q generates the field of degree ord_q(p), since any intermediate field containing it has degree divisible by ord_q(p). Its action is irreducible. After lifting the corresponding matrix, its residue is multiplication by a nonidentity scalar. Localness then makes the lifted matrix minus the identity invertible."))),
                DescribeRole.Theorem))));
}
