using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.MultiEntropy;

internal sealed class TripartiteReplicaStabilityRefutationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumChannels/gaddejainkrishnakulkarnisharma2024multientropy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Approximate saturation of tripartite replica coarse graining.",
        H("Marginal correlation at vanishing replica gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-ghz-correlation-and-entropy-limits"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation."
                    + "stable_moments_and_vanishing_gap"),
                H("Uniform moment floors and divergent mutual information"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Fix an integer replica order n at least two and a probability a strictly "
                    + "between zero and one. A weighted GHZ family places mass a on the first "
                    + "label and distributes the remainder equally over a growing set. Its "
                    + "three-party replica moment is at least a to the power n squared, and "
                    + "its merged moment is at least a to the power n. The nonnegative entropy "
                    + "gap tends to zero. The trace norm from the merged marginal to the product "
                    + "of its marginals tends to 2(1 − a²), and the quantum mutual information "
                    + "of that marginal diverges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("replica-gap-no-dimension-independent-modulus"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation."
                    + "no_dimension_independent_modulus"),
                H("Failure of a dimension-independent trace-norm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Even with these positive moment floors, every dimension-independent modulus "
                    + "that tends to zero fails to bound the trace norm from the merged marginal "
                    + "to the product of its marginals in terms of the Rényi entropy gap."))),
                DescribeRole.Theorem))));
}
