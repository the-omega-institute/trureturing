using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class MassComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The evaluated covariance price dominates the same-data cancellation mass relaxation.",
        H("A physically attained covariance value and its mass relaxation"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-covariance-mass-comparison"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/MassComparison.fixed_block_price_ge_same_data_mass"),
            H("One covariance, one energy matrix and one coupling test"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let I be any finite index type. Fix two real "
                + "scalars h, two complex complementary matrices B, a complex "
                + "full price D, two full tests E, one complex matrix N on I, "
                + "and I-by-two F and W0 with W0 W0*=F F* and full complex "
                + "cancellation zero. The mass relaxation consists of BOTH "
                + "complex columns u with total squared Hilbert norm Tr(W0 W0*) "
                + "and the SAME full complex cancellation equation. Its "
                + "energy is Re Tr(N u u*)-2 Re Tr(K* u), where K is the "
                + "actual coupling extracted from E. The mass sphere is "
                + "compact and contains W0, so this primal energy has an "
                + "attained least value even at zero mass. No zero-mass dual "
                + "attainment is asserted. Every compatible factor has the "
                + "original scalar mass and the exact N-energy Re Tr(N F F*). "
                + "The actual compatible maximizing reconstruction therefore "
                + "proves that this mass least value is at most Re Tr(N F F*) "
                + "minus twice the evaluated covariance support radical. "
                + "Adding the SAME original modulus trace and diagonal test "
                + "pairing, and subtracting that SAME N-energy, yields the "
                + "displayed fixed-block price comparison. This theorem "
                + "allows arbitrary N; positivity, a Lyapunov equation, the "
                + "special-support signed plane decomposition and any "
                + "nonnegative global price sign are separate obligations. "
                + "No independently selected scalar mass, matrix covariance "
                + "or coupling optimizer is identified with an actual source."))),
            DescribeRole.Theorem))));
}
