using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanZeroTailJumpSharpnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-scale synthesis and alternating reciprocal cells give lower bounds for the optimal jump constant.",
        H("Sharp balanced Nyman jumps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zero-tail-jump-energy-optimal"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal"),
                H("Finite balanced syntheses exceed twice their energy and give conditional sharpness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "For a real constant C below four, suppose C is at most two or the unit-interval "
                        + "indicator belongs to the half-line L2 closure of the natural-dilation span. "
                        + "There are finite complex coefficients of zero reciprocal moment whose "
                        + "complete weighted jump energy exceeds C times their squared synthesis norm.")),
                    Paragraph(Text(
                        "The coefficients (1, -2) give the unconditional witness for C at most two. "
                        + "Their jump at index j has modulus 1/j. The synthesis is bounded in modulus by "
                        + "one, vanishes past one, and vanishes on the second and fourth reciprocal cells. "
                        + "Its squared norm is at most 47/60. The squared jumps through index thirteen "
                        + "sum to more than 47/30.")),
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
                        "In the written argument, Báez-Duarte's Theorem 1.1 takes classical RH from "
                        + "the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis and gives the closure "
                        + "premise. The Lean theorem takes that closure premise explicitly."))),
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
