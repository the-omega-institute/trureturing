using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class FiveScreenShellDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/FiveScreenShell";
    private const string Digest = "Five optical screens have a sharp minimax error for a centered impulse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp recovery of a centered optical impulse"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("five-screen-shell-minimax"),
                DeclarationHandle.Create(Gid + ".five_screen_shell_minimax"),
                H("Different optical impulses can yield the same five noisy readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Five equally spaced screens measure a trace with a centered kink, "
                        + "a cubic polynomial background, an absolute cubic term and a quartic term. "
                        + "Positive spacing h is required to define the normalized screen difference.")),
                    Paragraph(Text(
                        "The signed difference cancels the cubic polynomial. If the absolute cubic "
                        + "and quartic coefficients are F/12 and Q/24, their contributions are "
                        + "−Fh²/3 and −Qh³/2. Under the bounds |F|≤D, |Q|≤M and screen error δ, "
                        + "the worst possible jump error is Dh²/3 + Mh³/2 + 8δ/h.")),
                    Paragraph(Text(
                        "Two explicitly constructed traces give all-zero noisy readings. "
                        + "Their jumps are opposite and differ by twice the error bound. "
                        + "Every estimator therefore has at least the stated worst-case error."))),
                DescribeRole.Theorem))));
}
