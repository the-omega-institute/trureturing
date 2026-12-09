using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Bloch;

internal sealed class CoherentPointerJointGuessDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Measurement/Bloch/CoherentPointerJointGuess";
    private const string Digest = "Joint pointer readout has an exact optimal guessing contrast.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Optimal guessing contrast of a joint pointer readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coherent-pointer-joint-guess"),
                DeclarationHandle.Create(Gid + ".coherent_pointer_joint_guess"),
                H("The transverse coordinate determines the optimal contrast"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the planar coefficients (u,w) of a binary observable inside "
                        + "the unit disk. Describe the symmetrized four joint effects by "
                        + "two nonnegative scalar parts and two squared norm bounds. "
                        + "The unit-disk condition gives the admissible observable scale.")),
                    Paragraph(Text(
                        "A proposed planar guess (x,y) is feasible exactly when the sum "
                        + "of its two distances to (u,w) and (−u,−w) is at most two. "
                        + "Projection onto the two unit directions with transverse "
                        + "coordinates w and −w bounds x. The upper bound is the "
                        + "nonnegative square root of one minus w squared and is attained.")),
                    Paragraph(Text(
                        "If the maximum is positive, attaining it fixes the second guess "
                        + "component, the outcome correlation parameter, and the vertical "
                        + "correlation coefficient. The proof also constructs a joint "
                        + "measurement at the zero-contrast endpoint."))),
                DescribeRole.Theorem))));
}
