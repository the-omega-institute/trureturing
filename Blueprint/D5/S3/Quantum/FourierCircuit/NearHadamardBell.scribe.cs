using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class NearHadamardBellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Noncommuting Bloch marginals near the physical Hadamard kernel frame",
        H("Noncommuting Bloch marginals near the physical Hadamard kernel frame"), Blocks(
            Describe.Lean(DescribeId.Create("mub-sharp-coordinate-heron"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron"),
                H("The two signed Heron constraints give the sharp coordinate bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three zero-sum physical site dots, the signed Heron inequalities force (x squared plus three) squared at most twelve. The upper bound of eleven sixteenths leaves room for error in the scalar frame readouts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-raw-shear-recovery"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.shear_from_raw_diagonals"),
                H("Two raw diagonal deviations bound both signed shears"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the actual kernel frame the distinct kernels and the identity sum kill shears between the first three modes. The Hadamard readout of the two remaining shears contains both sign combinations. Actual raw unit diagonals bound these deviations through the row distance. The displayed lemma gives the scalar inversion of the two signed readouts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-shared-pair-adapter"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap"),
                H("The two shared columns retain the signed shear correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two explicit real symmetric two-by-two matrices carry the actual signed shears. With positive diagonals and nonnegative determinants, the trace of their product plus twice the square root of its determinant gives the scalar cap with the same signed shears."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-near-hadamard-robust-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction"),
                H("At least one sheared two-mode Bell cap must fail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison parameter is at most one eight-hundredth. The hypotheses give the Heron constraints, the raw-to-rotated and rotated-to-proxy errors, the signed diagonal readouts, and the caps on the three two-mode products. The observations bound the normalized shears by one twenty-fourth and force one pair to violate its cap. The theorem takes the scalar comparison readouts as input."))), DescribeRole.Theorem))));
}
