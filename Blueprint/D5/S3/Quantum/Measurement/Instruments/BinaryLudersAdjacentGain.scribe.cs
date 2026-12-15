using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class BinaryLudersAdjacentGainDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/BinaryLudersAdjacentGain.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent count outcomes attain the sharp inverse gain for a strictly ordered binary Lüders spectrum.",
        H("Adjacent inverse count columns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-luders-adjacent-gain"),
                DeclarationHandle.Create(Module + "inverse_gain_eq_adjacent_max"),
                H("Adjacent-pair formula for inverse gain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n + 1 strictly ordered spectral values in [0, 1] and n ≥ 1, "
                        + "the gain equals one half of the largest sum of the ℓ¹ norms of two "
                        + "successive inverse columns. The adjacent counts are k and k + 1 "
                        + "for every k from zero through n − 1.")),
                    Paragraph(Text(
                        "The weighted omitted-factor sum has one interlacing root in each "
                        + "spectral gap in the original variable. Those roots lie strictly inside "
                        + "the unit interval even when the spectrum contains zero and one. "
                        + "Their transformed roots give a positive affine-factor product. "
                        + "The binomially normalized coefficients are the inverse column norms "
                        + "and form a positive log-concave sequence.")),
                    Paragraph(Text(
                        "An adjacent norm sum dominates the sum for any two distinct counts. "
                        + "The checkerboard signs make the total variation between adjacent "
                        + "inverse columns exactly half their norm sum. Substitution in "
                        + "inverse_gain_and_modulus gives the same sharp population bound "
                        + "and attainable error-budget modulus with the adjacent formula."))),
                DescribeRole.Theorem))));
}
