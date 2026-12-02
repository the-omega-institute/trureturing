using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic.Parity;

internal sealed class MoebiusOddFloorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integrated Möbius odd-floor kernel", H("Integrated Möbius Odd Floor"),
        Blocks(
            Describe.Lean(DescribeId.Create("sum-moebius-integrated-odd-floor"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/Parity/MoebiusOddFloor.sum_moebius_integrated_odd_floor"),
                H("Exact two-ramp convolution identity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For any real height T and nonnegative width w, integrate the parity "
                        + "of floor(exp(T−u)/n) over 0 < u ≤ w and sum these integrals against "
                        + "the Möbius values for 1 ≤ n ≤ floor(exp T). The sum equals "
                        + "min(w,max(0,T)) − 2 min(w,max(0,T−log 2)).")),
                    Paragraph(Text(
                        "The parity is the difference of two floor terms. After interchanging "
                        + "the finite sum and integral, all terms above floor(exp(T−u)) vanish. "
                        + "The earlier Möbius floor cancellation leaves the two activation "
                        + "indicators. Integrating their exact support lengths gives the formula."))),
                DescribeRole.Theorem))));
}
