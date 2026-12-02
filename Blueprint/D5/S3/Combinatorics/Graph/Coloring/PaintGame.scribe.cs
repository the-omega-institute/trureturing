using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class PaintGameDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/PaintGame.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/Coloring/PaintGame",
            "Finite complete multipartite painting games and their paint number.",
            "evidence-not-specified-by-formal-manifest"),
        H("The multipartite game model"),
        Blocks(
            Paragraph(Text("For part sizes a indexed by Fin r, a vertex is a pair (i, v) with v in Fin (a i). Distinct parts are completely joined and each part is independent. The graph is Mathlib's completeMultipartiteGraph on the types Fin (a i).")),
            Paragraph(Text("For positive m and nonnegative k, sikoraParts gives size m to the first two parts and size one to each of the remaining k parts. This is the complete bipartite graph with two sides of size m joined to a k-vertex clique. With k = 0 it is just the complete bipartite graph.")),
            Describe.Lean(
                DescribeId.Create("paint-legal-reply-independence"),
                DeclarationHandle.Create(Prefix + "legalReply_iff_independent"),
                H("Legal replies are independent subsets of the mark"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite part-size vector and all finite sets M and P of vertices, P is a legal reply to M exactly when P is a subset of M and is independent in the complete multipartite graph.")),
                    Paragraph(Text("Lister marks a nonempty set of unpainted vertices and deducts one token from each. Painter may paint any independent subset of the mark, including the empty set. After the reply, every remaining vertex must have positive tokens. A vertex painted on its last token is safe, and an empty remaining set is a win. The sum of remaining tokens decreases on every round from a safe position."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paint-sikora-paintability-equality"),
                DeclarationHandle.Create(Prefix + "sikora_paintable_iff_paintNumber_eq"),
                H("The target budget is the chromatic lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For all natural m and k with m positive, the joined graph is paintable with k + 2 tokens per vertex if and only if its paint number equals k + 2. The paint number is the least winning uniform budget. Each of the k + 2 parts is occupied initially, and marking every remaining vertex each round forces at least one round per occupied part."))),
                DescribeRole.Theorem))));
}
