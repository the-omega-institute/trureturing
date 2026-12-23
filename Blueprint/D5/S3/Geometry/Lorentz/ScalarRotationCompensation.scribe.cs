using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class ScalarRotationCompensationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/Lorentz/ScalarRotationCompensation";
    private const string Digest = "Scalar rotation compensation is rigid for kinetic Gram preservation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Kinetic Gram preservation under scalar doublet rotation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scalar-rotation-compensation"),
                DeclarationHandle.Create(Gid + ".scalar_rotation_compensation"),
                H("Exact compensation preserves every jet pairing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use a unit real rotation pair on a two-component scalar field. "
                        + "The derivative of the angle and the proposed compensation "
                        + "each have four real components. Each transformed kinetic "
                        + "pairing changes by two terms linear in their difference "
                        + "and one term quadratic in that difference.")),
                    Paragraph(Text(
                        "Averaging the squared jet norm over opposite reference jets "
                        + "cancels the linear terms. The excess equals the squared "
                        + "field norm times the sum of squared angle-derivative "
                        + "mismatches. A unit stationary field determines this "
                        + "coefficient uniquely.")),
                    Paragraph(Text(
                        "Preserving all kinetic pairings for every jet forces the "
                        + "compensation to equal the angle derivative in every "
                        + "axis. Exact compensation also suffices. The unit rotation "
                        + "pair is needed for the undisturbed kinetic scale."))),
                DescribeRole.Theorem))));
}
