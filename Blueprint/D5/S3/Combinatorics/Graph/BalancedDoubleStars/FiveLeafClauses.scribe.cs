using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class FiveLeafClausesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Clause consequences of the normal form for an avoiding coloring.",
        H("The restricted coloring clauses"),
        Blocks(
            Paragraph(Text("An edge has exactly one color. Each degree counter records whether a prefix has reached a given number of incident edges of that color. If distinct centers have degrees at most five in a color, they must be adjacent in that color or have a common neighbor in it.")),
            Paragraph(Text("The two minimum degrees constrain all vertices. A vertex of degree one in a color forces at least three vertices of degree greater than five in that color. A vertex of degree at most two forces at least one. The root row and the first differing nonroot entries give the order clauses."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafNormalization"))
        ]));
}
