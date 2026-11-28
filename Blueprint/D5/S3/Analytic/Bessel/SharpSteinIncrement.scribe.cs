using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Bessel;

internal sealed class SharpSteinIncrementDocument : IScribeDocumentDefinition
{
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Analytic/desalvo2026besselapproximation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp Bessel increment factor is attained at the first positive index.",
        H("Sharp Bessel indicator increment factor"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-bessel-increment-claim"),
                DeclarationHandle.Create("D5/S3/Analytic/Bessel/SharpSteinIncrement.claim"),
                H("DeSalvo’s Open Problem 8.1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        @"Prove the observed $\sup_{j}[G(j{+}1)/\nu+F(j{-}1)/(j(j{+}k))]=(1{+}o(1))/\nu$ "
                        + @"with the explicit analogue of $(1{-}e^{-\lambda})$, sharpening the constant $3$ in $\Lambda_{k,\nu}$.")),
                    Paragraph(Text(
                        "Let k be a nonnegative integer and ν a positive real. Normalize the weights "
                        + "νⁱ/(i!(i+k)!) by their sum over i ≥ 0 to obtain pᵢ. For j ≥ 1, "
                        + "the strict prefix below j is the source’s F(j−1) and the tail starting "
                        + "at j+1 is G(j+1). The centered solution at n+1 divides the prefix "
                        + "sum of indicator masses minus the corresponding prefix mass times the "
                        + "whole indicator mass by νpₙ.")),
                    Paragraph(Text(
                        "At each j ≥ 1 the greatest absolute increment over indicators of subsets "
                        + "of the natural numbers equals G(j+1)/ν + F(j−1)/(j(j+k)). This value is "
                        + "at most (1−p₀)/ν, with equality exactly at j=1. Over all indicators and "
                        + "positive indices the greatest absolute increment is (1−p₀)/ν. The mass "
                        + "p₀ is at most (k+1)/(k+1+ν), and for each fixed k the product of ν "
                        + "and the greatest increment tends to one as ν tends to infinity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sharp-bessel-increment-result"),
                DeclarationHandle.Create("D5/S3/Analytic/Bessel/SharpSteinIncrement.result"),
                H("Exact factor and unique maximizing index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The ratio test makes the normalization finite, and every mass is positive. "
                        + "Detailed balance relates successive masses by dⱼ₊₁pⱼ₊₁ = νpⱼ, where "
                        + "dⱼ = j(j+k). Comparing the resulting ratios term by term gives the two "
                        + "tail-ratio inequalities. In the centered increment the coefficients on "
                        + "indicator mass below and above j are nonpositive, and the coefficient "
                        + "on indicator mass at j is nonnegative. Their sum against the whole mass "
                        + "is zero, and the singleton at j attains the positive bound.")),
                    Paragraph(Text(
                        "Detailed balance cancels the changing terms in adjacent values of the "
                        + "envelope. The decrement is F(j−1)(1/dⱼ−1/dⱼ₊₁), which is strictly "
                        + "positive since the prefix contains p₀ and the death rates strictly "
                        + "increase. The first balance and total mass one give both the value at "
                        + "j=1 and the stated upper bound on p₀."))),
                DescribeRole.Theorem))));
}
