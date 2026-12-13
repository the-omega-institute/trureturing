using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class BoundaryDepthOptimizationDocument : IScribeDocumentDefinition
{
    private const string Curvature = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict boundary optimization at the radial threshold",
        H("The normalized stationary branch"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radial-stationary-branch"),
                DeclarationHandle.Create(Curvature + "BoundaryDepthOptimization.radial_stationary_branch"),
                H("Strict stationary minimum of the boundary profile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a real root ρ of the radial polynomial and a positive ratio z with "
                        + "2(a(1)+d(1))z⁵=3b(1). The coefficients a, d, and b are respectively the "
                        + "anchor squared-gap, anchor radial, and leading outer residue coefficients at cap ρ. "
                        + "The normalized boundary profile S is C³ at (0,z), where "
                        + "S(0,z)=(a(1)+d(1))z²+b(1)/z³. For every positive r, the time derivative "
                        + "satisfies ∂ₜS(0,r)=−r³(a′(1)+d′(1))−b′(1)/r². There is a C² branch y "
                        + "through z at t=0 with ∂ᵣS(t,y(t))=0 near zero. For a fixed interval about z and "
                        + "all t sufficiently close to zero, S(t,y(t)) is strictly smaller than S(t,r) "
                        + "at every other r in that interval.")),
                    Paragraph(Text(
                        "The branch derivative at zero is −M/F″(z), where M is the mixed derivative "
                        + "∂ₜ∂ᵣS(0,z) and F″(z) is the second radial derivative ∂ᵣ²S(0,z). Here "
                        + "M=−3z²(a′(1)+d′(1))+2b′(1)/z³ and "
                        + "F″(z)=2(a(1)+d(1))+12b(1)/z⁵. The implicit function theorem gives "
                        + "the stationary branch. The positive second derivative in r gives its "
                        + "strict minimum. The normalized Hessian also strictly decreases when "
                        + "the normalized mean deficit is reduced to its feasible boundary value "
                        + "at a fixed positive half-gap near this point."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "CubicDepthInfima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapWeakGap"))
        ]));
}
