using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class CompleteDecadeMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered logarithmic moment of complete decimal decades",
        H("Centered logarithmic moment of complete decimal decades"),
        Blocks(
            Describe.Lean(DescribeId.Create("centered-log-coefficient"),
                DeclarationHandle.Create(Module + ".centeredLogCoefficient"),
                H("Centered logarithmic moment per unit length"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coefficient M_d is the difference of (d+1) log(d+1) and d log(d), less (10/9) log(10), all divided by 9."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("centered-complete-decade-log-moment"),
                DeclarationHandle.Create(Module + ".centered_complete_decade_log_moment"),
                H("Exact centered mass and logarithmic moment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each digit from 1 through 9 and each natural K, the integral of the digit indicator minus 1/9 over the half-open prefix from 1 to 10^K vanishes. Its integral against log(t) equals (10^K - 1) M_d.")),
                    Paragraph(Text("The digit interval in decade j has length 10^j, one ninth of the decade length, so centering cancels the constant part of log(t) under decimal scaling. Evaluating the primitive t log(t) - t in each decade and summing gives the formula."))),
                DescribeRole.Theorem))));
}
