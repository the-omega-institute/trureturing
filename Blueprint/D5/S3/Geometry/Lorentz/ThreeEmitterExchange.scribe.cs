using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class ThreeEmitterExchangeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exchange and dissipation must align to attain the smallest dissipative linewidth.",
        H("Collective linewidth with coherent exchange"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-emitter-modal-linewidth"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/ThreeEmitterExchange.modal_linewidth"),
                H("Exact exchange-mismatch linewidth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For three equally spaced emitters, reflection symmetry splits the single-excitation propagation into one odd mode and two even modes. In the even block the diagonal exchange difference is x and its off-diagonal entry is the square root of two times j. The dissipative diagonal difference is b and the off-diagonal entry is the square root of two times a.")),
                    Paragraph(Text("In units of the isolated linewidth, the complex effective matrix is the real exchange matrix minus i times half the dissipative matrix. The difference of its two eigenvalues is a square root of the stated discriminant. The magnitude of the imaginary part of this square root is the splitting of decay rates about their mean. The corresponding dissipative splitting is the square root of q.")),
                    Paragraph(Text("The theorem determines the square of the imaginary part and expresses exactly the loss in its magnitude through the square of the mismatch ax minus bj. Equality of the modal and dissipative splittings holds precisely when ax equals bj, including vanishing discriminants and degenerate dissipative matrices.")),
                    Paragraph(Text("The two real equations obtained by squaring the real and imaginary parts of the complex root yield a product identity. Its sign bounds the imaginary part. Factoring the squared bound gives the linewidth-deficit formula when q is positive. These statements apply to the specified even-sector complex discriminant. A radiative interpretation requires the effective exchange, linewidth and common-transition model."))),
                DescribeRole.Theorem)), []));
}
