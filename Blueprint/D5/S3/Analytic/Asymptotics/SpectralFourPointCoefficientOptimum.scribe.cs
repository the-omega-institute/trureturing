using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralFourPointCoefficientOptimumDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralFourPointCoefficientOptimum";
    private const string Digest = "Two linear constraints determine the unique optimal four-point coefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Optimal coefficients for a four-point contrast"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-four-point-coefficient-optimum"),
                DeclarationHandle.Create(Gid + ".spectral_four_point_coefficient_optimum"),
                H("Unique optimum under two linear coefficient constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let h, C and q be positive. For coefficients k,e≥0, assume e≤hk "
                        + "and e≤q−Ck. Set K=q/(h+C) and E=hK. They are positive and "
                        + "saturate both constraints, so E=hK=q−CK. Every admissible pair "
                        + "satisfies e≤E, and the normalized quantity e/(8+4k+2e) is "
                        + "at most hq/[8(h+C)+(4+2h)q]. Equality in the normalized bound "
                        + "holds exactly when k=K and e=E.")),
                    Paragraph(Text(
                        "Multiply e≤hk by C and e≤q−Ck by h. Adding gives "
                        + "(h+C)e≤hq, so e≤E. Both score denominators are positive. "
                        + "The cross-multiplied objective difference is "
                        + "E(8+4k+2e)−e(8+4K+2E)=8(E−e)+4K(hk−e). "
                        + "The two terms are nonnegative, and their sum vanishes exactly "
                        + "when e=E and hk=e. Substitution gives the displayed optimal score.")),
                    Paragraph(Text(
                        "For a four-point contrast Δ³−kΔ²+eΔ, the sum of the absolute "
                        + "values of its four sample coefficients is 8+4k+2e when k,e≥0. "
                        + "The coefficient calculation applies once the two linear "
                        + "spectral constraints have been established for the chosen window."))),
                DescribeRole.Theorem))));
}
