using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class SpinOneMatterEndpointsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed heavy–light matter dispersion gives opposite spin-one energy inequalities at total momenta eight and nine.",
        H("Exact endpoint comparisons for the spin-one mixed opening"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-bounds"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/SpinOneMatterEndpoints.endpoint_bounds"),
                H("The allowed split interval and the upper trial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the existing specified heavy and light energies. At total momentum eight, for every heavy radius p between one and two inclusive, the energy sum at radii p and eight minus p exceeds sqrt(32). At total momentum nine, the trial radii two and seven have energy sum below sqrt(81/2).")),
                    Paragraph(Text("At radii between one and two, the heavy energy lies above one half the radius plus 109/80. For light radii between six and seven, compare the diagonal frequency with the spectral gap to bound the energy below by one half the radius plus 297/1000. The two slopes cancel in the endpoint sum, yielding a uniform lower comparison. An independent upper estimate applies to the second and seventh radii.")),
                    Paragraph(Text("The experiment establishes the minimizing interval at the first endpoint and uniqueness of the physical opening. This theorem supplies the two explicit endpoint inequalities."))),
                DescribeRole.Theorem)
        ), []));
}
