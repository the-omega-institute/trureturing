using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveRetainedMomentDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment";

    private static DocumentBlock Claim(string name, string title, string statement) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform moments of twelve directions control two retained-block readouts.",
        H("Twelve directions and retained-block compression"),
        Blocks(
            Claim("average_quadratic_mul", "Bilinear contraction",
                "For any two real four-by-four matrices A and B, the average of the product of " +
                "their two quadratic readouts equals (tr(A)tr(B) plus the entry pairing plus " +
                "the entry pairing with B transposed) divided by twenty-four."),
            Claim("retained_energy_estimate_of_skewProjection", "Compression from Gram deficits",
                "Write F(M) for tr(MᵀM) and K(T) for (T − Tᵀ)/2. For real four-by-four matrices D, U, J and T, " +
                "assume Jᵀ = −J, JᵀJ = I, (K(T) + JK(T)J)/2 = 0 and 8 − F(D) − F(U) ≤ ε. " +
                "For each of the twelve directions v = (e_i ± e_j)/sqrt(2) with i < j, " +
                "assume ((Dv)·(Tv))² + ((Uv)·(Tv))² ≤ 2 − ‖Dv‖² − ‖Uv‖² " +
                "and ‖v−Dv‖² + ‖Jv−Uv‖² ≤ q. For t > 0, the estimate is " +
                "(1−3(1+1/t)q)F(T) + (tr(T)² + tr(JᵀT)²)/2 ≤ 3(1+t)ε."))));
}
