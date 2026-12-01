using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist;

internal sealed class MollifiedMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mollified quadratic-twist second moment", H("Mollified Moment"),
        Blocks(
            Describe.Lean(DescribeId.Create("primitive-quadratic-twist-mollified-moment"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/"
                    + "MollifiedMoment.sum_sq_mollified_quadTwist_div_le"),
                H("Normalized moment on a compact strip"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a primitive character ψ of conductor f, a parity j ∈ {0, 1} with "
                        + "ψ(−1) = −(−1)^j, and a compact subset K of Re s ≥ 1/2 + a, "
                        + "with 0 < a ≤ 1/8. The primes d in (X, 2X] that are 7 modulo 8 "
                        + "and coprime to f index the twists χ_d. "
                        + "The mollifier uses μ(m)χ_d(m)m^(−s) through U = ⌊X^(a/3)⌋. "
                        + "There is a single C > 0 such that for all integers X ≥ 2 and all s ∈ K, "
                        + "the sum of |L(s, χ_d)M_d(s) − 1|² divided by X is at most C X^(−a²/2).")),
                    Paragraph(Text(
                        "Split the theta Mellin integral at 1/√(2fX), and truncate the retained "
                        + "Gaussian series through N = ⌊X^(1/2+a/16)⌋. Regroup its product "
                        + "with the mollifier by mn. Through U, Möbius cancellation leaves "
                        + "only the difference between the retained weight and the full Mellin "
                        + "factor. Above U, the divisor and logarithm bounds at exponent a/16 "
                        + "give a square-resonant saving U^(−3a/2) and an off-resonant saving "
                        + "X^(−a/12−133a²/192).")),
                    Paragraph(Text(
                        "The dual theta moment, retained Gaussian truncation, and cancelled head "
                        + "are bounded in the unnormalized Mellin numerator. The compact positive "
                        + "lower bound for the Gaussian Mellin factor gives the final normalization. "
                        + "[Source derivation](https://github.com/the-omega-institute/"
                        + "trureturing-requests/issues/764#issuecomment-7253618614)")),
                    Paragraph(Text(
                        "At a fixed point s in the compact set, each twist with L(s, χ_d) = 0 "
                        + "contributes one to the unnormalized sum. Thus at most C X^(1−a²/2) "
                        + "twists in the block vanish at that point."))),
                DescribeRole.Theorem))));
}
