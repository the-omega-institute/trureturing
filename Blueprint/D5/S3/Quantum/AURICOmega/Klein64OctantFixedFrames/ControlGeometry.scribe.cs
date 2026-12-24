using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class ControlGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real two-level readout geometry for a finite spectator.",
        H("Rotation and interpolation of two-level readouts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contract-next-frame-local-conjugation"),
                DeclarationHandle.Create(Module + "contract_nextFrame_local_conj"),
                H("Conjugation on the two-level factor rotates the reduced output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take a frame with constant diagonal and scale the off-diagonal entries by c. " +
                    "If an orthogonal conjugation on the two-level factor preserves the same diagonal, " +
                    "the normalized square of the retained frame conjugates accordingly. Tracing out " +
                    "the finite spectator leaves conjugation by the original two-by-two matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reaches-iff-disk"),
                DeclarationHandle.Create(Module + "reaches_iff_disk"),
                H("A vertical bound and radial witnesses determine a closed disk"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a set of admissible states with real X and Z readings, suppose that rotations " +
                    "preserve admissibility and act on the readings by the double angle. If the Z " +
                    "reading is bounded in magnitude by R and every vertical point between zero and R " +
                    "occurs, the attainable pair is exactly the closed radius-R disk. The rotation " +
                    "can move every nonzero pair to the vertical axis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("interpolated-ratio"),
                DeclarationHandle.Create(Module + "interpolated_ratio"),
                H("Every radius below the retained-energy cap is realized"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let d be positive and K nonnegative. A mixture coefficient t between zero and one " +
                    "realizes every reading between zero and c²K/(d+c²K) through the ratio " +
                    "(ct)²K/(d+(ct)²K). The proof solves for t using a square root and handles a " +
                    "zero cap directly."))),
                DescribeRole.Theorem))));
}
