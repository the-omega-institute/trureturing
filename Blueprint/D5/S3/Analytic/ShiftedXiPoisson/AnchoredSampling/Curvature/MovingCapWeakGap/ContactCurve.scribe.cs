using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactCurveDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact contact of the moving upper depth",
        H("Transition between cap contact and an interior optimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-curve"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap/ContactCurve.moving_cap_contact_curve"),
                H("Exact contact and joint attainment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a root ρ of the radial numerator, set A=anchorScaleCoefficient(ρ,1), "
                        + "b=leadingGap(ρ,1) and k=(3b/(2A))^(1/5). Use weights (1,0,t⁵) and "
                        + "cap c=ρ/(1−tW). Minimize the Hessian over normalized depths "
                        + "0<u<v≤1 and Euclidean unit directions.")),
                    Paragraph(Text(
                          "A function W⋆ is C² at zero and W⋆(0)=k. For every (t,W) sufficiently "
                        + "close to (0,k) with t>0, the infimum is attained at a unique depth "
                        + "pair and at precisely two opposite unit directions there. "
                        + "The upper depth v equals one exactly when W≤W⋆(t).")),
                    Paragraph(Text(
                          "In scaled half-gap and mean-deficit coordinates (r,q), the cap "
                        + "constraint is q≥r. The reduced depth Hessian at the limiting "
                        + "stationary point (k,k) is diagonal with entries 10A and 2D, where "
                        + "D=radialCoefficient(ρ,ρ,1). The implicit function theorem gives a "
                        + "stationary point that equals (k,W) at t=0 for W near k. The W derivative of its "
                        + "deficit minus half-gap equals one at (0,k), giving W⋆.")),
                    Paragraph(Text(
                          "Positive curvature persists locally. Uniform localization puts "
                        + "the entire sublevel of width t⁵ inside a compact feasible region "
                        + "within that neighborhood. The local minimum exists there and equals "
                        + "the global infimum. An interior minimum must be the unconstrained "
                        + "stationary point. When that point is strictly feasible, strict "
                        + "convexity makes it the unique feasible minimum."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeakGapLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap"))
        ]));
}
