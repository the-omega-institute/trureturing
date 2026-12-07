using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens;

internal sealed class PsiPowerExcursionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Mertens/PsiPowerExcursions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A genuine zeta zero with real part larger than a positive exponent forces both signs of the Chebyshev psi error to exceed arbitrary multiples of that power along arbitrarily large cutoffs.",
        H("Signed Chebyshev power excursions from a zeta zero"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-psi-excursions"),
                DeclarationHandle.Create(Prefix + "psi_two_sided_power_excursions_of_off_line_zero"),
                H("Positive and negative power excursions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a zero rho with 0 < sigma < Re rho < 1, a positive multiplier M, and any cutoff X, there are u,v > X with psi(u) − u > M times u to the power sigma and v − psi(v) > M times v to the power sigma. The proof applies a polar Laplace obstruction separately to the two signs, using a nonzero residue at the actual zero and regularity along the positive real axis."))),
                DescribeRole.Theorem))));
}
