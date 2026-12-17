using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class SingularIntegratingFactorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A divergent integrating factor gives zero downstream flux and exact branch mass.",
        H("Flux for a singular integrating factor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("branch-flux-mass"),
                DeclarationHandle.Create("D5/S3/Analysis/SingularIntegratingFactor.branch_flux_mass"),
                H("Zero endpoint flux and exact mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On an open finite interval a measurable integrating factor is positive and nondecreasing. Its derivative equals the factor times the nonnegative rate, and it diverges at the downstream endpoint. For a nonnegative constant source, the flux is the source times the upstream integral of this weight divided by the current weight.")),
                    Paragraph(Text("The flux is nonnegative and bounded by the source times the distance from the upstream endpoint. To obtain zero downstream flux, split the numerator at an interior point near that endpoint. The earlier contribution is a fixed finite number divided by a divergent weight. The later contribution is bounded by the source times the remaining short interval length.")),
                    Paragraph(Text("The quotient rule yields the source minus the rate times the flux. Subtracting the flux from the linear source primitive gives a continuous function with nonnegative derivative, so that derivative is integrable and its integral is exactly the source times the interval length.")),
                    Paragraph(Text("The planar radiation lapse experiment uses this law on each oriented nonzero sign interval. Its damping rate is the trace derivative coefficient divided by the absolute drift speed. The analytic viscosity and periodic gluing arguments supply the branch structure. [Planar radiation lapse](https://github.com/the-omega-institute/trureturing-experiments/issues/2731)"))),
                DescribeRole.Theorem)
        ), []));
}
