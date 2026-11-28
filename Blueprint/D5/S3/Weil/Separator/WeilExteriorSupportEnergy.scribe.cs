using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class WeilExteriorSupportEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Support length controls the actual archimedean jump energy, including disconnected supports.",
        H("Exterior support and gamma energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("support-volume-jump-energy-lower"),
                DeclarationHandle.Create("D5/S3/Weil/Separator/WeilExteriorSupportEnergy.support_volume_jump_energy_lower"),
                H("A support-volume lower bound"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let f be a Weil test function vanishing outside a measurable set S of length "
                        + "at most 2r, where r is positive. The squared mass of f times the full "
                        + "radial gamma tail outside the interval (-r,r) is at most the native "
                        + "archimedean jump energy. The statement uses nonnegative extended integrals; "
                        + "the native mass and jump energy are finite ordinary integrals.")),
                    Paragraph(Text(
                        "In the symmetric double integral, retain both S times its complement and "
                        + "its complement times S. They contribute equally and together cancel "
                        + "the factor one half that relates the double integral to the positive-shift energy. "
                        + "At each source point, compare S with the interval of radius r centered there. "
                        + "The missing inner region has at least the measure of the extra outer region. "
                        + "An antitone radial kernel is larger on the former, which gives the common tail floor.")),
                    Paragraph(Text(
                        "This exterior exchange extends the singular power-kernel argument in "
                        + "Di Nezza, Palatucci and Valdinoci, Hitchhiker's guide to the fractional Sobolev spaces, "
                        + "Lemma 6.1 (arXiv:1104.4345), to arbitrary antitone extended kernels. "
                        + "No infinite kernel integral is subtracted. The gamma kernel is assigned infinity "
                        + "at the origin; its product with the zero diagonal increment is zero. "
                        + "The result assumes no statement about zeta zeros. It supplies an energy estimate, "
                        + "while a complete Weil positivity bound also requires the prime and pole terms."))),
                DescribeRole.Theorem)),
        []));
}
