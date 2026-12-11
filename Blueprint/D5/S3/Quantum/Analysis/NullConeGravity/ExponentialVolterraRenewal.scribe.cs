using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class ExponentialVolterraRenewalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite-interval Volterra resolvent gives exact cancellation of two radiation decay profiles.",
        H("Exponential Volterra renewal"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exponential-volterra-renewal"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal.renewal_and_responses"),
                H("Exact renewal and transfer of three profiles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write m(x)=3/8 (exp(−x/4)−exp(−3x/4)) and r(x)=3/16 (1−exp(−x)). The resolvent satisfies r(x)=m(x)+∫₀ˣ m(y)r(x−y)dy. The theorem uses oriented real interval integrals, so its identities hold for every real x. The causal application uses x≥0.")),
                    Paragraph(Text("For hν(x)=exp(−νx), the response hν(x)+∫₀ˣ r(x−y)hν(y)dy has the exact coefficient 0, 0 or 8/7 on hν for ν=1/4, 3/4 or 7/4 respectively. The remaining terms are constant and proportional to exp(−x). The proof integrates the products exp(−ay)exp(−b(x−y)) by an explicit antiderivative for distinct rates.")),
                    Paragraph(Text("The compatible radiation decay argument uses these identities after its logarithmic-time change of variables. Its bounds on the time-dependent kernels and its matching to the undifferentiated constraint are supplied by the written proof. [Compatible radiation decay experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3089)"))),
                DescribeRole.Theorem)
        ), []));
}
