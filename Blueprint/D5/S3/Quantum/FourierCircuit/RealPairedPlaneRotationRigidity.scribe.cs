using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class RealPairedPlaneRotationRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three actual real plane overlap transfers with flat rank-one mean-zero compressions have a globally consistent orientation.",
        H("Real paired-plane rotation rigidity"),
        Blocks(
            Describe.Lean(DescribeId.Create("real-paired-plane-common-quarter-turn"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/RealPairedPlaneRotationRigidity.common_plane_quarter_turn"),
                H("A common quarter-turn across all three planes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take three real two-by-two orthogonal matrices. For each entry sequence, compress its diagonal three-by-three matrix to the mean-zero plane using the normalized columns (r,-r,0) and (t,t,-2t). "
                    + "Assume every compressed matrix has determinant zero and squared Frobenius energy two thirds. "
                    + "These equations fix the squared sums of the four entry sequences. If the three orientations differ, a singleton orientation forces both entries of its first unit row to vanish, a contradiction. "
                    + "Consequently conjugation of the quarter-turn matrix by all three orthogonal matrices gives the same signed quarter-turn. The theorem is the literal plane-transfer core, not an end-to-end antiunitary MUB theorem."))), DescribeRole.Theorem))));
}
