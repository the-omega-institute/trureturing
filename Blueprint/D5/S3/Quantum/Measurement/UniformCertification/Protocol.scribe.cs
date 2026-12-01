using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ProtocolDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/Protocol";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies.",
        H("Adaptive finite-copy certification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-density"),
                DeclarationHandle.Create(Module + ".Density"),
                H("Density"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-pure"),
                DeclarationHandle.Create(Module + ".Pure"),
                H("Pure"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-pure-density"),
                DeclarationHandle.Create(Module + ".pure_density"),
                H("Pure density"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-born-nonneg"),
                DeclarationHandle.Create(Module + ".born_nonneg"),
                H("Born nonneg"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-born-sum"),
                DeclarationHandle.Create(Module + ".born_sum"),
                H("Born sum"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-transcript"),
                DeclarationHandle.Create(Module + ".transcript"),
                H("Transcript"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-acceptance"),
                DeclarationHandle.Create(Module + ".acceptance"),
                H("Acceptance"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-randomizedacceptance"),
                DeclarationHandle.Create(Module + ".randomizedAcceptance"),
                H("Randomizedacceptance"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-adaptive-transcript"),
                DeclarationHandle.Create(Module + ".adaptive_transcript"),
                H("Adaptive transcript"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-adaptive-acceptance"),
                DeclarationHandle.Create(Module + ".adaptive_acceptance"),
                H("Adaptive acceptance"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-deterministic-acceptance"),
                DeclarationHandle.Create(Module + ".deterministic_acceptance"),
                H("Deterministic acceptance"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-certifies"),
                DeclarationHandle.Create(Module + ".Certifies"),
                H("Certifies"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("Claim"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The source states “If a state can be uniformly certified under the condition that the state is pure, the condition can be removed.” For every positive register size, normalized complex target, and positive epsilon below the numerical bound, finite-copy certification under the purity promise would imply finite-copy certification for all density matrices, using the same two fidelity thresholds and probability 2/3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-no-unpromised"),
                DeclarationHandle.Create(Module + ".no_unpromised"),
                H("No unpromised"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies."))),
                DescribeRole.Theorem)),
        []));
}
