using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class PrimePowerLayersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An irreducible residue action forces a subgroup to be a full layer.",
        H("Invariant Prime-Power Layers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("invariant-eq-layer"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.invariant_eq_layer"),
                H("Classification by layers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pull an invariant subgroup back by multiplication by the deepest possible power of p. Its residue image is invariant. A zero image would put the subgroup one layer deeper. A full image allows successive lifting until the modulus kills the remainder."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("card-layer"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.card_layer"),
                H("Layer cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The p^j layer is the product of f copies of the scalar p^j layer in ZMod (p^k). In each coordinate, the additive generator p^j has order p^(k-j)."))),
                DescribeRole.Theorem))));
}
