using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class BandRateDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rate for a clipped planar shell",
        H("Rate for a clipped planar shell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-planar-cutoff-shell-rate"),
                DeclarationHandle.Create(Module + ".normalized_planar_cutoff_shell_rate"),
                H("Linear error for a clipped planar shell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the disk Hq₁²+Dq₂²≤R², integrate the planar weight on b₁≤F<b₂ and q₁−q₂≤(x₂−x₁)/d, averaging the slice parameter over [0,1]. Divide the resulting integral by b₂−b₁. The radius bracket, radial slope and weight estimates give an error proportional to e on each fully retained radial interval.")),
                    Paragraph(Text("The upper level lies at most Bt² above p. At a cap crossing, the assumed quadratic growth about the face coordinate m allows a shift of Jt². The crossing point is therefore within normalized tangential distance t√((B+J)/κ) of the face minimizer. The corresponding angular measure is O(t), and t≤e lets the clipped contribution enter the same bound.")),
                    Paragraph(Text("The exact elliptic Jacobian is r/(√H√D). The angular integral of the leading normalized radial density is 16k√a/(G√H), and the conclusion bounds the absolute error by the sum of the explicit radial and angular constants times e."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell"))
        ]));
}
