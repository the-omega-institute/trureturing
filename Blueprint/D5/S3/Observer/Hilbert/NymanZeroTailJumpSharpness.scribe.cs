using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanZeroTailJumpSharpnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternating reciprocal cells give the sharp jump constant under natural-span approximation.",
        H("Sharp balanced Nyman jumps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zero-tail-jump-energy-optimal"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal"),
                H("A finite balanced synthesis exceeds every smaller constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "Suppose the unit-interval indicator belongs to the half-line L2 closure of "
                        + "the natural-dilation span. For every real C below four, there are finite "
                        + "complex coefficients of zero reciprocal moment whose complete weighted "
                        + "jump energy exceeds C times their squared synthesis norm.")),
                    Paragraph(Text(
                        "The half-line approximation error bounds the reciprocal moment. "
                        + "Subtracting that moment at dilation one places the target in the closure "
                        + "of the balanced span. Positive integer dilation preserves that span, and "
                        + "differences of two dilated targets give reciprocal interval indicators.")),
                    Paragraph(Text(
                        "Take an alternating block on the cells indexed from M through 2M minus one. "
                        + "Its squared norm is 1/(2M). Its interior jumps alone yield a ratio of at "
                        + "least 4 minus 8/(M+1). The finite Balazard jump readouts are continuous on "
                        + "the half-line Hilbert space, so a strict margin persists on one actual "
                        + "balanced finite synthesis. The complete jump sum dominates these terms.")),
                    Paragraph(Text(
                        "Báez-Duarte's Theorem 1.1 supplies the closure premise from classical RH "
                        + "in the literature. The Lean theorem takes that closure premise explicitly."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanZeroTailJump")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanBeurlingConeResidual")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/BalazardReciprocalCells"))
        ]));
}
