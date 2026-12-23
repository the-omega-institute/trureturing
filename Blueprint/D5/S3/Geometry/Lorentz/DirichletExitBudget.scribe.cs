using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class DirichletExitBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite interval with absorbing endpoints has a quadratic occupation potential.",
        H("Discrete Dirichlet profile for a constant source"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-dirichlet-exit-budget"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/DirichletExitBudget.exit_profile_iff"),
                H("Unique quadratic solution on the interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix two endpoint values at zero and a constant second difference on the intervening integer sites. The value at each site is the constant source times the product of that site's distances from the endpoints. Subtract this quadratic from any solution. The remaining second difference is zero, so the residual is linear. The endpoint values make it vanish.")),
                    Paragraph(Text("For a symmetric walk with two absorbing endpoints, a unit source measures the expected total number of transient visits before absorption, including the starting site. The repeated scattering replay uses this profile for the cumulative two-step rotor coherence. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1982"))),
                DescribeRole.Theorem)), []));
}
