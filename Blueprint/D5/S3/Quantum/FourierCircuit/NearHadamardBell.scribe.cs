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
            Describe.Lean(DescribeId.Create("mub-shared-pair-adapter"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap"),
                H("The two shared columns retain the signed shear correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two explicit real symmetric two-by-two matrices carry the actual signed shears. Assume positive diagonals and nonnegative determinants, and assume that the trace of the product plus twice the square root of its determinant is at most four. The resulting scalar cap uses the same signed shears."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-near-hadamard-robust-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction"),
                H("At least one sheared two-mode Bell cap must fail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison parameter is at most one eight-hundredth. Nine visible-weight readings supply paired Heron, the errors bounded by eight and sixteen times the comparison parameter, and a proxy equal to either sign of one minus half the weight. The three fourth-mode weights r, s and t sum to three. The pairings are (x,s,t), (y,t,r) and (z,r,s). For each shear the absolute half-sum and half-difference with its companion are bounded by eight times the comparison parameter. Each pair also supplies nonnegative block determinants and the cap on the two-mode product. The observations bound the normalized shears by one twenty-fourth and force one pair to violate its cap. The theorem takes the scalar comparison readouts as input."))), DescribeRole.Theorem))));
}
