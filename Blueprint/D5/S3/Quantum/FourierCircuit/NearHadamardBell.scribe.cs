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
                Blocks(Paragraph(Text("For three zero-sum physical site dots, the signed Heron inequalities force (x squared plus three) squared at most twelve. The extremal scalar pattern is a pair of opposite dots and a zero. The rational upper bound eleven sixteenths leaves room for frame error."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-raw-shear-recovery"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.shear_from_raw_diagonals"),
                H("Two raw diagonal deviations bound both signed shears"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the actual kernel frame the distinct kernels and the identity sum kill shears between the first three modes. The Hadamard readout of the two remaining shears contains both sign combinations. Actual raw unit diagonals bound these deviations through the row distance. The displayed lemma is the exact scalar inversion, not a diagonalization assumption."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-shared-pair-adapter"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.shared_pair_adapter"),
                H("The two shared columns retain the signed shear correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The checked expression converts the actual two-mode trace and the product of the two Gram determinants into the corrected squared nuclear norm. The bridge from physical factors to those trace and determinant hypotheses is supplied as ordinary mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-near-hadamard-robust-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.robust_kernel_chart"),
                H("At least one sheared two-mode Bell cap must fail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With row distance at most one eight-hundredth, the raw-to-proxy estimate and the signed Walsh readout give all nonkernel weights above nine sixteenths, and both normalized shears are bounded by one twenty-fourth. Among the three fourth-mode weights some pair has product at least one. This pair violates the actual cap, even when the Grams fail to commute. The matrix-geometry assembly is written; no near-Hadamard extraction or unrestricted MUB-six conclusion is claimed."))), DescribeRole.Theorem))));
}
