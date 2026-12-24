using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class TransportedResidualGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak isometric evolution preserves chronological record pairings in its transported residual Gram limit.",
        H("Transported residual Gram of weak cocycles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("transported-residual-gram"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/TransportedResidualGram.transported_residual_gram"),
                H("Full cross-interval record Gram limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider a sequence of isometric ordered evolution maps on a complex Hilbert space with weak operator pairing limits that form a cocycle. Assume complementary squared norm balance, chronological restart and disjoint interval orthogonality for a record in a second Hilbert space.")),
                    Paragraph(Text("Transport each history vector to a common terminal time by the section evolution. Its Gram limit is the Gram of the limiting bulk and outgoing record pair. For two ordered intermediate times this follows by cancelling the common isometric evolution, and by the orthogonality and restart of the limiting records. The conjugate inner-product identity handles reversed order.")),
                    Paragraph(Text("Subtract the intermediate limiting bulk continuation from each transported section history. Four limiting pairings yield the full record Gram for any two intervals, including overlaps. The transported residual has weak limit zero, satisfies an exact restart identity at every finite section, and is asymptotically orthogonal across disjoint intervals.")),
                    Paragraph(Text("The coupled standing radiation application supplies the weak cutoff convergence and exact physical record identities. The theorem is the Gram and chronology part of the high-occupation representation in trureturing-experiments experiment #2578. The construction of moving isometric record embeddings and the corresponding scattering representation require further approximation arguments."))),
                DescribeRole.Theorem)
        ), []));
}
