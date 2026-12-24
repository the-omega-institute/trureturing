using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PulseControl;

internal sealed class VirtualZCorrectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection";
    private const string Order = "D5/S3/Quantum/Dynamics/TwoPulseOrder";
    private static readonly LibraryNoteRef McKay = LibraryNoteRef.Create("D5/L/LieTheory/mckay2017efficientz");
    private static readonly LibraryNoteRef Switch = LibraryNoteRef.Create("D5/L/HilbertOperators/aslanbas2026entangling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Bloch errors and exact axial correction counts for a reversed pulse word.",
        H("Chapter 11.3–11.4 · Virtual Z correction of a fixed reversed word"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-word-virtual-z-correction"),
                DeclarationHandle.Create(Module + ".virtualZ_correction"),
                H("Sharp slot errors and exact correction count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(McKay, Switch),
                Blocks(
                    Paragraph(Text("The Hamilton pulses A and B use real angles α and β and unit equatorial imaginary axes. "
                        + "The target is P = BA and the reversed word is Q = AB. The three single-insertion candidates "
                        + "are ZAB at the output, AZB in the middle, and ABZ at the input. The same input x is sent "
                        + "through P and the candidate R in one common frame. The error is the attained maximum "
                        + "of the squared chord between RxR̄ and PxP̄ over all unit pure x.")),
                    Paragraph(Text("Write z for the axial coefficient of P and a₋ and a₊ for the product of "
                        + "the scalar pulse coefficients minus and plus the dot product of their imaginary parts, respectively. "
                        + "The uncorrected squared error is 16 z²(1 − z²), by "),
                        Ref(Order + ".order_geometry"), Text(". The slot-relative lifts for the three comparisons are "
                        + "PQ̄, ĀPB̄, and Q̄P. Each has scalar part 1 − 2z². Their axial coefficients are "
                        + "2za₋, 2za₊, and 2za₋, in that order.")),
                    Paragraph(Text("For a fixed axial phase Z and its corrected word R, let D = P̄R be the "
                        + "relative lift in the common input frame. For every unit pure input x the squared "
                        + "chord is 4(1 − Re(D)² − (Im(D) · x)²). The scalar part of D equals the scalar "
                        + "overlap of Z with the slot-relative lift C. The squared worst-case error is "
                        + "4(1 − Re(D)²), and the maximizing unit inputs are exactly those perpendicular "
                        + "to Im(D), including every unit input if Im(D) vanishes. "
                        + "Projecting C onto the scalar and axial coordinates and normalizing gives the best "
                        + "phase up to sign. Every phase is optimal when the projection vanishes. "
                        + "Both end slots attain 16 z²(1 − z² − a₋²), and the middle slot attains "
                        + "16 z²(1 − z² − a₊²). When z is nonzero, the middle beats the ends exactly "
                        + "when the product of the two scalar pulse coefficients and the imaginary dot product "
                        + "is positive, and ties exactly when that product is zero.")),
                    Paragraph(Text("Zero insertions suffice exactly when z² is zero or one. In all other cases, "
                        + "one insertion suffices exactly when both pulse half-angle cosines vanish, so both pulses "
                        + "are half-turns modulo full rotations. In that case any of the three slots admits an exact "
                        + "correction. Otherwise two insertions are necessary and sufficient. "
                        + "At both ends use the same phase W, obtained by normalizing a₋ + zk. "
                        + "If this projection is zero, take W = 1. The resulting quaternion word WQW equals P.")),
                    Paragraph(Text("For two quarter-turns with axes separated by 60 degrees, z² = 3/16, "
                        + "a₋ = 1/4, and a₊ = 3/4. The squared errors before correction, with the best end, "
                        + "and with the best middle insertion are 39/16, 9/4, and 3/4, respectively.")),
                    Paragraph(Text("McKay and coauthors give the ideal virtual axial operation and the broader "
                        + "single-qubit synthesis construction. The fixed-word optimum uses quaternion "
                        + "coordinates and norm multiplicativity, with the existing uncorrected "
                        + "pure-state chord theorem as its starting point."))),
                DescribeRole.Theorem)),
        edges: [DocumentEdge.Dependency.Create(GidRef.Create(Order))]));
}
