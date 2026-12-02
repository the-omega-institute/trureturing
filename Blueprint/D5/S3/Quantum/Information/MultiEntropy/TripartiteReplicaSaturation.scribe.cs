using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.MultiEntropy;

internal sealed class TripartiteReplicaSaturationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumChannels/gaddejainkrishnakulkarnisharma2024multientropy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in finite tripartite replica coarse graining.",
        H("Saturation of tripartite replica coarse graining"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("replica-saturation-product-marginal"),
                DeclarationHandle.Create("D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation."
                    + "E_saturation_iff_all_mergers"),
                H("Saturation characterizes product marginals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a normalized pure state on three finite parties and every integer replica "
                    + "order at least two, each pair merger saturates the original moment inequality "
                    + "exactly when the reduced state on that pair is the product of its two marginals. "
                    + "The absolute-moment bound has the same equality criterion. In a Schur basis "
                    + "the trace equality forces every off-diagonal entry to vanish. The resulting "
                    + "normality forces the positive Gram matrix to commute with the replica cycle. "
                    + "That cycle permutes only one party's replica labels, which forces the two-party "
                    + "marginal to factor. The proof also covers singular marginals."))),
                DescribeRole.Theorem))));
}
