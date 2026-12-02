using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist;

internal sealed class BadPrimeCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bad primes among primitive quadratic twists", H("Bad Prime Count"),
        Blocks(
            Describe.Lean(DescribeId.Create("primitive-quadratic-twist-bad-prime-count"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/"
                    + "BadPrimeCount.card_bad_quadTwist_primes_le"),
                H("A bound for the number of primes with a zero in the window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a primitive character ψ of conductor f, a parity j ∈ {0, 1} with "
                        + "ψ(−1) = −(−1)^j, and 0 < a ≤ 1/8. Let a circle of radius R > 0 "
                        + "centered at c lie in Re s ≥ 1/2 + a, and suppose every point of "
                        + "the window W has distance at most R − δ from c for some δ > 0.")),
                    Paragraph(Text(
                        "For X ≥ 2, count the primes d in (X, 2X] that are 7 modulo 8, "
                        + "coprime to f, and whose primitive twist L-function vanishes "
                        + "somewhere in W. There exists C > 0 independent of X such that "
                        + "this count is at most C X^(1−a²/2).")),
                    Paragraph(Text(
                        "For each bad prime choose a single zero w_d in W. Its mollification "
                        + "error E_d = L(χ_d, ·) M_d − 1 is holomorphic on the disk, since "
                        + "the character is nonprincipal and the mollifier is a finite "
                        + "Dirichlet polynomial. The square E_d(w_d)² equals one. "
                        + "Cauchy's formula makes the normalized integral of the sum of "
                        + "E_d(z)²/(z − w_d) equal to the prime count. On the circle each "
                        + "denominator has modulus at least δ, so the circle norm bound and "
                        + "the pointwise second moment give the estimate with a factor R/δ. "
                        + "[Source derivation](https://github.com/the-omega-institute/"
                        + "trureturing-requests/issues/764#issuecomment-7254549489)"))),
                DescribeRole.Theorem))));
}
