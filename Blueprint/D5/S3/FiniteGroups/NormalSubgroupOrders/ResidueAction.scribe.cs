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
                Blocks(Paragraph(Text("For distinct primes p and q, p is nonzero modulo q, so f = ord_q(p) is positive. A scalar of order q generates the field of degree f, since any intermediate field containing it has degree divisible by f. Its action is irreducible. For every positive k the lifted matrix reduces to multiplication by a nonidentity scalar. The local reduction map then makes the lifted matrix minus the identity invertible."))),
                DescribeRole.Theorem))));
}
