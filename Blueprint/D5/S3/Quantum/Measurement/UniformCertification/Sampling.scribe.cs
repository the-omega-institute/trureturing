using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SamplingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/Sampling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors.",
        H("Independent finite-copy estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-sampleweight"),
                DeclarationHandle.Create(Module + ".sampleWeight"),
                H("Sampleweight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite setting and outcome type, sample count m and transcript x, its independent product probability is the product of the setting-dependent probabilities over all setting-copy pairs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-frequency"),
                DeclarationHandle.Create(Module + ".frequency"),
                H("Frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every event family, sample count and transcript, the frequency at each coordinate is the sum of its sample indicators divided by m."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-eventmean"),
                DeclarationHandle.Create(Module + ".eventMean"),
                H("Eventmean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every setting-dependent probability family and event family, the exact mean is the sum of each outcome probability times its event indicator."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-weight-sum"),
                DeclarationHandle.Create(Module + ".weight_sum"),
                H("Weight sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every setting-dependent law whose weights sum to one in each setting and any sample count m, the independent product weights sum to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-concentration"),
                DeclarationHandle.Create(Module + ".concentration"),
                H("Concentration"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let I and A be finite index and outcome types, with decidable equality on I. For each i in I, let p(i,a) be nonnegative real weights on A summing to one, and let E(i,a) be a Boolean event. For a natural number m > 0 and a real tolerance e > 0, take m independent outcomes per index under the product law. The total weight of histories x of type I × Fin m → A with at least one i whose empirical E-frequency differs from its p-mean by at least e is at most card(I)/(m e²)."))),
                DescribeRole.Theorem)),
        []));
}
