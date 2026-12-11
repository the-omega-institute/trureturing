using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class ConnectionKernelsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Symmetries of the connection set", H("Symmetries of the connection set"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-connection-rotate"),
                DeclarationHandle.Create(Prefix + "connection_rotate"), H("Rotation of the three families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map on pairs induced by cycling the triple coordinates permutes the three families. It respects ordinary set membership even when the families coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-actkernel-sourcerow-cycle"),
                DeclarationHandle.Create(Prefix + "actKernel_sourceRow_cycle"), H("Preservation of cyclic kernels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cyclic rotation of the output is a reindexing of the source-row sum, using diagonal invariance under the common shift."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-actkernel-sourcerow-diagonalinvariant"),
                DeclarationHandle.Create(Prefix + "actKernel_sourceRow_diagonalInvariant"), H("Preservation of diagonal invariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugation by a common element permutes the connection set, so the sum preserves diagonal invariance."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplepairing-actkernel-connection"),
                DeclarationHandle.Create(Prefix + "triplePairing_actKernel_connection"), H("Reduction to one translation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For cyclic and diagonally invariant kernels the three families give the same pairing as the pair (h,h⁻¹). Each distinct element contributes that pairing once."))),
                DescribeRole.Theorem)),
        []));
}
