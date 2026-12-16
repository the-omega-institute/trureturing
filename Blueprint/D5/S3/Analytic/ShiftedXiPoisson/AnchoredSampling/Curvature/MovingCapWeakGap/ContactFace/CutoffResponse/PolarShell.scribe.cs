using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class PolarShellDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Planar shells in elliptic polar coordinates",
        H("Planar shells in elliptic polar coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-planar-cutoff-shell-tendsto"),
                DeclarationHandle.Create(Module + ".normalized_planar_cutoff_shell_tendsto"),
                H("The normalized planar shell limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Scale the two depth coordinates by √H and √D before passing to polar coordinates. The radial Jacobian in the original coordinates is r/(√H√D).")),
                    Paragraph(Text("At a=HD/(H+D) the limiting cap is tangent to the ellipse at one angle. All other angles satisfy the strict cap inequality. The divided radial shell is uniformly bounded, so integration over the angle and the unit threshold parameter gives 16k√a/(G√H) times the level increment."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell"))
        ]));
}
