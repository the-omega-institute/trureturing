using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactOptimizerInvariantLawDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed law is independent of the attaining optimizer",
        H("A fixed optimizing direction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-observation-independent"),
                DeclarationHandle.Create(
                    Moving + "ContactOptimizerInvariantLaw.moving_cap_contact_observation_independent"),
                H("Identical signed measures at attaining pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ use the cap ρ/(1−tW) and weights (1,0,t⁵). "
                        + "Near (0,k) with t>0, any two attaining minimizers of the directional "
                        + "Hessian over legal ordered depths and unit directions have the same "
                        + "depth pair and their directions agree up to sign. "
                        + "Here k=(3L/(2α₀))^(1/5), with leading gap L and anchor scale coefficient α₀.")),
                    Paragraph(Text(
                          "At any threshold ε their signed pushforward measures in the centered "
                        + "contact chart are equal. The attained direction estimate at the common "
                        + "depth forces their determinant to vanish. Reversing the optimizer "
                        + "direction reverses each direction in the full-circle parameterization. "
                        + "The directional second derivative and signed determinant are invariant "
                        + "under this simultaneous reversal, so the conditioned domains and "
                        + "their measured readings agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-offset-law-every-optimizer"),
                DeclarationHandle.Create(
                    Moving + "ContactOptimizerInvariantLaw.moving_cap_contact_offset_law_every_optimizer"),
                H("The finite-offset law for every attaining choice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the same root, cap and weights there is a contact curve W⋆ "
                        + "that is twice continuously differentiable at zero with W⋆(0)=k. "
                        + "Near contact and for t>0 the infimum is attained. All attaining "
                        + "minimizers share the depth pair, whose upper depth equals 1 exactly "
                        + "when W≤W⋆(t).")),
                    Paragraph(Text(
                          "Along a path approaching (0,k,0) with t and ε eventually positive, "
                        + "let (W−W⋆(t))/√ε converge to a finite κ. At every sufficiently "
                        + "late point, each attaining minimizer yields a finite positive "
                        + "conditioning mass and, after normalization, the probability of "
                        + "every Borel event is within any prescribed positive tolerance of its "
                        + "uniform probability on the reference region with signed parameter √a κ. "
                        + "The parameter a is the harmonic coefficient A D/(A+D) with A five "
                        + "times the anchor scale coefficient and D the radial coefficient. "
                        + "This permits a fixed choice of minimizer along the path."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactJointDirection")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactOffsetJointDistribution"))
        ]));
}
