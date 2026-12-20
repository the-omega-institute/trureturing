using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kempe;

internal sealed class VoltageCoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite simple graph admits a prime cyclic cover with no four-cycle and connected preimages of connected induced subgraphs containing a nonempty closed trail.",
        H("Prime cyclic voltage covers"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-prime-cover"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Kempe/VoltageCover.exists_prime_cover"),
                H("A prime-fold cover with connected lifts of cyclic restrictions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Index the unoriented edges and orient each by a fixed ordering of the vertices. " +
                        "Give edge i the voltage 2ⁱ in its chosen direction and −2ⁱ in reverse. " +
                        "Work modulo a prime exceeding the sum of the positive edge labels. " +
                        "A nonempty trail uses distinct edges. The positive and negative label sums " +
                        "have different binary supports and are both smaller than the prime, so " +
                        "their difference is nonzero modulo the prime.")),
                    Paragraph(Text(
                        "The cover joins two lifted vertices when their base vertices are adjacent " +
                        "and the sheet at the target is the sheet at the source plus the directed " +
                        "voltage. Projection is locally bijective. Opposite vertices in a lifted " +
                        "four-cycle cannot project to the same vertex, since they are distinct " +
                        "neighbors of a common vertex. Its projection would be a closed trail " +
                        "with zero voltage, so no four-cycle exists.")),
                    Paragraph(Text(
                        "In a preconnected induced subgraph with a nonempty closed trail, each " +
                        "lifted traversal of that trail advances the sheet by the same nonzero " +
                        "voltage. Its multiples visit every sheet over the start vertex. Lifting " +
                        "base paths from that vertex reaches every vertex of the preimage."))),
                DescribeRole.Theorem))));
}
