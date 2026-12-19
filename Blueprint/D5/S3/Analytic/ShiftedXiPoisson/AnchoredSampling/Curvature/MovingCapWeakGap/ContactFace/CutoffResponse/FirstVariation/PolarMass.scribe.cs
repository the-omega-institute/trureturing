using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class PolarMassDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differentiating a weighted polar sublevel",
        H("Differentiating a weighted polar sublevel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-interval-polar-mass-derivative"),
                DeclarationHandle.Create(Module + ".fixed_interval_polar_mass_hasFDerivAt"),
                H("Differentiating a weighted polar sublevel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Substitute r=Ru in each radial slice, where R is its implicit endpoint and u ranges over [0,1]. The transformed density includes the polar Jacobian and the factor from the interval substitution.")),
                    Paragraph(Text("The mixed weight at contact is proportional to u sin θ, whose zero set has measure zero. Smooth dependence of the signed mixed weight and the remaining factors on a compact sample region provides a common integrable bound. Differentiation gives the integral of the product derivative with the sign of the base mixed weight."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/RadialSublevel")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell"))
        ]));
}
