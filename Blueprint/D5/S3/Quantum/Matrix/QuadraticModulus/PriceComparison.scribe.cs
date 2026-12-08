using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class PriceComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual same-modulus reconstruction attains the evaluated full fixed-block price minimum.",
        H("A full fixed-block price minimum"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-attained-full-block-price"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/PriceComparison.attained_fixed_block_price"),
            H("The price and tests are fixed before every source"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let I be any finite index type, h two real "
                + "scalars, B two Hermitian complex matrices on I, D any complex "
                + "matrix on Unit+I, and E two Hermitian tests on that SAME "
                + "ambient space. Fix complex I-by-two F and an actual initial "
                + "W0 with W0 W0*=F F* and zero full cancellation. For every "
                + "compatible W, reconstruct A(W) from its actual two Hermitian "
                + "blocks and define g(W)=Re Tr(D Q(A(W))) "
                + "-sum_a Re Tr(E_a H_a(W)). "
                + "Put K(i,a)=E_a(inr i,inl unit). Let d be the fixed diagonal "
                + "test pairing, consisting of the scalar E_a(0,0)h_a and "
                + "the full complementary trace Tr((E_a)plane B_a), taking "
                + "real parts and summing over both components. "
                + "Let MC be the evaluated support radical of the SAME F,K "
                + "and cancellation kernel. Then "
                + "Gamma=Re Tr(D Q(A(W0)))-d-2MC is the LEAST element "
                + "of the actual price image of the compatible fiber. "
                + "In particular Gamma is attained by a literal complex source, "
                + "and every compatible source has price at least Gamma. "
                + "The attaining same-modulus reconstruction supplies image "
                + "membership. The universal coupling bound supplies the "
                + "lower-bound direction. Both use the same fixed D and E, "
                + "and all matrix cross terms are retained. "
                + "The theorem needs no positivity assumption on D for this "
                + "exact minimization identity. It asserts no nonnegative "
                + "sign of Gamma, universal all-support price, original sharp "
                + "norm constant or actual matching for the whole problem."))),
            DescribeRole.Theorem))));
}
