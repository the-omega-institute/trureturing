using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt;

internal sealed class SparseMangoldtRoundingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rounding the dyadic labels and cutting off the Mangoldt series give explicit error bounds.",
        H("Rounding and Truncation of Sparse Mangoldt Samples"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rounded-interval-error"),
                DeclarationHandle.Create(Prefix + "rounded_interval_error"),
                H("Dyadic interval and rounding error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each natural j and each of its j+1 affine cosine nodes tᵢ, "
                        + "put N = 2ʲ, xᵢ = Ntᵢ and rᵢ = floor(xᵢ+1/2). "
                        + "Then N ≤ rᵢ ≤ 2N and |rᵢ−xᵢ| ≤ 1/2.")),
                    Paragraph(Text("The cosine bound places xᵢ in [N,2N]. The floor inequalities "
                        + "then give the interval and the absolute error."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("truncation-gap"),
                DeclarationHandle.Create(Prefix + "truncation_gap"),
                H("Exponential tail of the finite observation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each natural j and node i, let N = 2ʲ and m = j+1. "
                        + "The full centered exponential sum at rᵢ minus the finite centered sample "
                        + "through 2Nm² is nonnegative and at most 72Nm exp(−m²/2). "
                        + "It is also at most 72m.")),
                    Paragraph(Text("Each omitted term has n > 2Nm². Since rᵢ ≤ 2N, split its "
                        + "exponential majorant into two factors exp(−n/(4N)). One is at most "
                        + "exp(−m²/2). In the other, Λ(n) ≤ log N+n/N leads to the geometric "
                        + "majorant with coefficient log N+8 and ratio exp(−1/(8N)). Its sum "
                        + "is at most (log N+8)(1+8N) ≤ 72Nm. Finally, j log 2 ≤ m²/2 gives "
                        + "N exp(−m²/2) ≤ 1. https://github.com/the-omega-institute/trureturing-requests/issues/961"))),
                DescribeRole.Theorem))));
}
