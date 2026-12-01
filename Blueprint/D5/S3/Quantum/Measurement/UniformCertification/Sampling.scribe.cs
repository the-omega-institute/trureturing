using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SamplingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/Sampling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors.",
        H("Independent finite-copy estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-sampleweight"),
                DeclarationHandle.Create(Module + ".sampleWeight"),
                H("Sampleweight"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-frequency"),
                DeclarationHandle.Create(Module + ".frequency"),
                H("Frequency"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-eventmean"),
                DeclarationHandle.Create(Module + ".eventMean"),
                H("Eventmean"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-weight-sum"),
                DeclarationHandle.Create(Module + ".weight_sum"),
                H("Weight sum"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sampling-concentration"),
                DeclarationHandle.Create(Module + ".concentration"),
                H("Concentration"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The product law of m independent outcomes per index i assigns total probability at most card(I)/(m e²) to histories with any empirical frequency differing from its exact mean by at least e."))),
                DescribeRole.Theorem)),
        []));
}
