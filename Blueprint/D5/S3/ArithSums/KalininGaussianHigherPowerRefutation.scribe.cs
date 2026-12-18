using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithSums;

internal sealed class KalininGaussianHigherPowerRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/ArithSums/KalininGaussianHigherPowerRefutation";
    private const string Digest =
        "Kalinin's Gaussian higher-power congruence fails at p = 29 and k = 25.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kalinin2025wolstenholme");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("A fourth-power obstruction at exponent 25"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kalinin-gaussian-higher-power-claim"),
                DeclarationHandle.Create(Gid + ".claim"),
                H("Kalinin's displayed congruence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "In arXiv:2504.07978v1, §3, Conjecture 1, display (5), the sum ranges over "
                        + "1 ≤ n, m < p with p coprime to n² + m². For each integer k ≥ 1 and "
                        + "prime p > 17, it asserts that the sum of (n + mi)⁻ᵏ vanishes in "
                        + "ℤ[i]/(p^e), where e = 4 − ((k − 1) mod 4).")),
                    Paragraph(Text(
                        "The paragraph following display (5) separately suggests that a bound "
                        + "p > ck for some absolute constant c may be required."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kalinin-gaussian-higher-power-result"),
                DeclarationHandle.Create(Gid + ".result"),
                H("The counterexample at p = 29 and k = 25"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Reducing the real and imaginary coordinates identifies the Gaussian "
                        + "quotient with the quadratic algebra over ℤ/(p^e) where i² = −1. "
                        + "For each admitted pair, the kernel-checked inverse in the quotient "
                        + "is (n − mi) times the modular inverse of n² + m².")),
                    Paragraph(Text(
                        "At p = 29 and k = 25 the modulus is 707281. Each of the 28 rows "
                        + "has 26 admitted pairs. The certificate checks the norm inverses "
                        + "and the row sums at i = 34522 and i = −34522, giving residues "
                        + "97556 and 463391. The two evaluations yield the Gaussian residue "
                        + "634114 + 73167i. The first evaluation alone contradicts vanishing.")),
                    Paragraph(Text(
                        "Jiang and Sun's Theorem 1.1 gives a related obstruction at exponent "
                        + "28 modulo 29 by specializing the split root polynomial. The "
                        + "certificate here concerns exponent 25 modulo 29⁴."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kalinin-2025-gaussian-higher-power-congruence-refutation"),
                    ResolutionKind.Refuted))),
        anchors: [
            Anchor.ParseCanonical("lit/kalinin2025wolstenholme"),
            Anchor.ParseCanonical("lit/jiangsun2025padic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.NumberTheory.Zsqrtd.GaussianInt")]));
}
