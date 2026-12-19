using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionTraceCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover genuine dual-number coordinates from a divided trace.",
        H("Recover genuine dual-number coordinates from a divided trace"),
        Blocks(
            Describe.Lean(DescribeId.Create("recover-dual-coordinates"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.recover_dual_coordinates"),
                H("A single centered calibration element determines both coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the Mathlib dual-number algebra over a field, define the divided trace τ(a+bε)=a+b. If τ(B)=0, the residue of B is nonzero, and 2 is invertible, the ratio τ(B³)/(2τ(B²)) equals that residue. For every A, τ(A)−τ(AB)/residue equals the residue of A, and subtracting it from τ(A) gives the first-order coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dual-trace-pair-determinant"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.dual_trace_pair_determinant"),
                H("The trace-pair determinant is the negative squared coordinate determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary dual numbers A,B in any field characteristic, the determinant τ(A²)τ(B²)−τ(AB)² equals minus the square of the determinant of their two coordinate columns. Taking B=1 gives −(A.snd)², so a zero determinant tests the vanishing first-order coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recover-dual-residue"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.recover_dual_residue"),
                H("The residue is recovered from its own centered trace even in the vanishing branch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any dual number A with decidable field equality and 2 invertible, center B=A−τ(A). The residue is τ(A) plus τ(B³)/(2τ(B²)) if τ(B²) is nonzero and plus zero otherwise, when the centered residue is zero. These are identities in the specified dual-number trace model. The field application identifies the quotient modulo the square of the maximal ideal with dual numbers and normalizes the uniformizer coordinate so that the divided trace sends both 1 and ε to 1. Proving the radical of the divided-trace pairing and the transported functional is a separate number-theoretic obligation."))), DescribeRole.Theorem))));
}
