using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class RemainderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Remainder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parseval turns a subpolynomial counting error into a vanishing moving-tail square mean.",
        H("A vanishing moving discrepancy tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("remainder-parseval-bound"),
                DeclarationHandle.Create(Prefix + "remainder_parseval_bound"),
                H("Remainder parseval bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C real, U>0, N>=1 natural, and assume that the absolute counting error is at most C t to the one-eighth power for all t>=U. This envelope implies C>=0. The root mean square of R(S,U) is at most 2 abs(E(S,U))/sqrt(D(U)) plus sqrt(8 pi integral_(U,infinity) E squared/D divided by N) plus (N-1)sqrt(8 pi integral_(U,infinity) E squared/D squared divided by N). The first term uses the inclusive boundary value E(S,U)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remainder-meansquare-power-bound"),
                DeclarationHandle.Create(Prefix + "remainder_meanSquare_power_bound"),
                H("Remainder meanSquare power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, real C, U>0 and natural N>=1 under the absolute counting-error bound C t to the one-eighth power for all t>=U, the square mean of R(S,U) is at most 12C squared U^(-7/4)+32 pi C squared U^(-3/4)/N+(96 pi C squared/11) N U^(-11/4). The envelope implies C>=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remainder-meansquare-sqrt-bound"),
                DeclarationHandle.Create(Prefix + "remainder_meanSquare_sqrt_bound"),
                H("Remainder meanSquare sqrt bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, real C and natural N>=1, assume the absolute counting-error bound C t^(1/8) for every t>=sqrt(N). The square mean of R(S,sqrt(N)) is at most (12C squared+32 pi C squared+96 pi C squared/11)N^(-3/8). The positive-height envelope implies C>=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tendsto-remainder-meannorm-sqrt-of-power"),
                DeclarationHandle.Create(Prefix + "tendsto_remainder_meanNorm_sqrt_of_power"),
                H("Tendsto remainder meanNorm sqrt of power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real C satisfying an eventual absolute counting-error bound C t^(1/8), the root mean square of the remainder above sqrt(N) tends to zero as the natural sample size N tends to infinity. Evaluating the eventual envelope at a positive height implies C>=0."))),
                DescribeRole.Theorem))));
}
