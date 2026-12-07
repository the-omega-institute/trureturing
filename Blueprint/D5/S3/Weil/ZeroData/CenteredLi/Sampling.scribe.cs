using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class SamplingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Sampling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer sampling of differentiable packets is controlled by their continuous energy.",
        H("Integer samples from continuous packet energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("discrete-sampling"),
                DeclarationHandle.Create(Prefix + "discrete_sampling"),
                H("A sampling estimate on the complete interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let f and fprime map the real line to the complex numbers. Assume that both are continuous and that f has derivative fprime at every real point. For every natural N, sum_(0<=n<N) |f(n)|^2 is at most twice the integral from zero to N of |f(t)|^2+|fprime(t)|^2. No frequency separation is assumed, and N=0 is included."))),
                DescribeRole.Theorem))));
}
