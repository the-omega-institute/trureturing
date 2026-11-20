using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class PeriodicMPSBlockRigidityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recovering bond algebra multiplication from cyclic traces",
        H("Recovering bond algebra multiplication from cyclic traces"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsblockrigidity-block-equivs"),
                DeclarationHandle.Create(Module + ".block_equivs"),
                H("Equal block tensors determine linear equivalences"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose the products in each block span the bond algebra. Equality of the full cyclic trace tensors identifies the kernels of the block maps through the nondegenerate trace pairing. This gives linear equivalences on both block images."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("periodicmpsblockrigidity-block-multiplication-rigidity"),
                DeclarationHandle.Create(Module + ".block_multiplication_rigidity"),
                H("The repeated block recovers multiplication"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two equally long blocks have the same linear equivalence. Preservation of their triple trace pairing forces its image of the identity to be central and the map to be a nonzero scalar times an algebra equivalence."))),
                DescribeRole.Theorem))));
}
