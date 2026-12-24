using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class FutureDuhamelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The future Duhamel integral for the forced oscillator.",
        H("Future Duhamel integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("future-duhamel-oscillator"),
                DeclarationHandle.Create("D5/S3/Analysis/FutureDuhamel.oscillator"),
                H("The future integral satisfies the oscillator equation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a nonzero frequency and an integrable forcing with values in a real Banach space. At a continuity point of the forcing, the derivative of the future sine integral divided by the frequency is the negative future cosine integral. Differentiating the latter gives the forcing at that time minus the squared frequency times the displacement.")),
                    Paragraph(Text("The sine and cosine addition formulas express both moving integrals using two trigonometric moments of the forcing. Differentiating these moments produces the boundary forcing term. The remaining terms give the homogeneous oscillator.")),
                    Paragraph(Text("These identities apply to the tensor response after subtracting its free scattering profile. The source in that equation comes from the delayed conformal stress. [Tensor scattering experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3454) · [Tensor stress history](https://github.com/the-omega-institute/trureturing-experiments/pull/3451)"))),
                DescribeRole.Theorem)), []));
}
