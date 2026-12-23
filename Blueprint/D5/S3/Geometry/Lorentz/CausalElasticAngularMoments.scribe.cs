using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class CausalElasticAngularMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse angular scattering can change a cross stress while preserving the lower moments.",
        H("Angular moments of elastic scattering"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("causal-elastic-angular-moments"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/CausalElasticAngularMoments.weighted_moments_and_cross"),
                H("Quarter-turn cancellation and the reflected cross stress"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At fixed longitudinal velocity, rotate the two transverse coordinates by successive quarter turns. A transverse traceless quadratic changes sign on each quarter turn. The sum of the four quadratic values and the sums weighted by each of the three velocity components vanish. A scalar factor common to the orbit preserves each cancellation.")),
                    Paragraph(Text("Reflect one transverse coordinate in the cross-stress sum. The diagonal part of the quadratic cancels. The result is four times the common scalar weight times the off-diagonal coefficient times the squares of both transverse coordinates.")),
                    Paragraph(Text("The elastic-scattering replay uses this orbit in each spatial Fourier direction. The transport weight depends only on the longitudinal velocity. The projection identifies the surviving cross component in the retarded response. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1940"))),
                DescribeRole.Theorem)), []));
}
