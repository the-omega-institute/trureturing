using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TransverseDataDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse derivatives of the actual cutoff data",
        H("Transverse derivatives of the actual cutoff data"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("transverse-face-level-jet"),
                DeclarationHandle.Create(Module + ".transverse_face_level_jet"),
                H("Transverse derivative of the face level"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the zero-time line the stationary pair is (k,w) and the smooth contact gap quotient is one. At the minimizing face coordinate u=D/(H+D), the derivative of the face energy in w is −4Hu³/(3k)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-transverse-density-jet"),
                DeclarationHandle.Create(Module + ".actual_transverse_density_jet"),
                H("Transverse derivative of the polar density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a level with transverse slope b′, the radial endpoint slope is the difference between b′ and the cubic energy derivative, divided by 2√a. The zero-time separation has zero slope. Substitution into the density gives two angular corrections proportional to cos θ and cos³ θ."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass"))
        ]));
}
