using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class EqualSpokeFourierCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-spoke Fourier collision from a normalized autocorrelation",
        H("Equal-spoke Fourier collision from a normalized autocorrelation"), Blocks(
            Describe.Lean(DescribeId.Create("equal-spoke-fourier-collision"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision.normalized_spoke_autocorrelation"),
                H("A unit-phase mixed spoke with zero cyclic autocorrelation forces two equal Fourier entries or a real triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the three complementary amplitudes by one common scalar with squared modulus one sixth. The mixed overlap includes its original phase with unit modulus. Cramer elimination uses no determinant inverse, so both singular and nonsingular cases reach the same exact residual factor. A kernel-checked Laurent census and its evaluation at the actual complex phases force the collision or real mode. This is a local overlap theorem, not a completion or global mutual unbiasedness theorem."))),
                DescribeRole.Theorem))));
}
