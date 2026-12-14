using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchDisagreementCoefficientDocument : IScribeDocumentDefinition
{
    private const string Moving = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leading volume coefficient for angular branch disagreement",
        H("A limit at fixed scaled excess"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-branch-disagreement-coefficient"),
                DeclarationHandle.Create(Moving +
                    "ContactBranchDisagreementCoefficient.moving_cap_contact_branch_disagreement_coefficient"),
                H("Positive limit in the signed coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix the radial root, the nominal offset W=k and the moving-cap weights (1,0,t⁵). "
                        + "For each sufficiently small fixed ε>0, divide the Lebesgue volume of the signed-chart "
                        + "symmetric difference at Q+εt² by t. The result tends to an explicit positive depth integral "
                        + "as t decreases to zero. Every eventually attaining choice of reference direction gives the same limit.")),
                    Paragraph(Text(
                          "At a fixed depth pair (r,q), the limiting margin is ε minus the limiting reference excess. "
                        + "When this margin is positive, squaring the reflected tests yields a quadratic in b². "
                        + "The difference of the positive square roots of its endpoints gives half the signed slice length. "
                        + "After division by t, the limit of the full slice length is four times the absolute limiting "
                        + "mixed coefficient divided by the limiting directional separation. For negative margin "
                        + "the slice is eventually empty.")),
                    Paragraph(Text(
                          "The feasible limiting depths have 0<r≤q. The equality level has at most two q-values "
                        + "over each r and thus has depth measure zero. Localization and the linear slice bound "
                        + "give an integrable majorant, so dominated convergence integrates the pointwise limits. "
                        + "The two-sided volume bound supplies strict positivity of the resulting integral."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchDisagreementVolume")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactOptimizerInvariantLaw"))]));
}
