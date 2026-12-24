using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchRelativeProfileDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact saturation and relative accuracy of the contact profile",
        H("Where the weighted ellipse becomes full"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contact-profile-eq-iff-saturated"),
                DeclarationHandle.Create(Moving + "ContactBranchRelativeProfile.contact_profile_eq_iff_saturated"),
                H("Exact onset of saturation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "For H,D,k,G₀>0 and offsets L<M, the weighted profile has Φ(L)=Φ(M) "
                        + "if and only if L≥√(1/H+1/D).")),
                    Paragraph(Text(
                          "Increasing the offset enlarges the feasible region. Below zero there is a "
                        + "strict strip between the two energy boundaries near a point with u=0 and v>0. "
                        + "For a nonnegative offset below the cutoff, use a point along (1/H,−1/D) "
                        + "inside the ellipse between the two cuts. The strict conditions hold on an "
                        + "open set of positive area with nonzero |v|. At and beyond the cutoff the full "
                        + "ellipse gives the same mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-contact-branch-relative-error"),
                DeclarationHandle.Create(Moving + "ContactBranchRelativeProfile.uniform_contact_branch_relative_error"),
                H("Uniform relative error at the actual infimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root there is a local contact curve W* with W*(0)=k that is "
                        + "C² at zero. For (t,w) near (0,k) with t>0, the Hessian infimum is attained. "
                        + "The attaining references share the same restored depth pair, whose upper "
                        + "depth equals 1 exactly when w≤W*(t). The profile Φ is positive for every "
                        + "finite offset. Use the signed disagreement E at the infimum plus s²t² "
                        + "and set κ=(w−W*(t))/s.")),
                    Paragraph(Text(
                          "For each η>0, some δ>0 gives |vol(E)/(ts³Φ(κ))−1|<η for every "
                        + "0<t,s<δ, |w−k|<δ and every attaining reference.")),
                    Paragraph(Text(
                          "Each finite offset admits an open region with positive density. "
                        + "Monotonicity bounds the mass below once the offset is bounded below. "
                        + "At negative infinity the known endpoint limit gives a positive lower "
                        + "bound on (−κ)Φ(κ). Together these facts bound (1+max(0,−κ))Φ(κ) away from "
                        + "zero, so the uniform weighted estimate yields a uniform relative estimate."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
