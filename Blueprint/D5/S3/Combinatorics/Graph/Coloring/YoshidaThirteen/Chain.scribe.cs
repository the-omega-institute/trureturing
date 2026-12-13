using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen;

internal sealed class ChainDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common five-edge link allows a monochromatic terminal copy to extend to a Ramsey chain.",
        H("A six-link Ramsey chain on thirteen vertices"),
        Blocks(Describe.Lean(DescribeId.Create("chain-from-terminal"),
            DeclarationHandle.Create(Prefix + "chain_from_ordinary"),
            H("From ordinary forcing to chain forcing"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let G be a simple graph on ten vertices with six edges and maximum degree " +
                    "at most three, containing a copy of the disjoint union of a three-vertex path and three single edges. If every " +
                    "two-coloring on thirteen vertices contains a monochromatic copy of G, every " +
                    "such coloring contains a Ramsey chain ending at G.")),
                Paragraph(Text("Reserve the six-edge terminal copy and then find an available " +
                    "monochromatic five-edge link. The 67 or more available edges force four disjoint " +
                    "edges of one color. Reserve matchings of sizes four, three, two, and one in " +
                    "descending order. Before the last three choices at least 63, 60, and 58 edges " +
                    "remain, respectively. Every link avoids all previously reserved edges. The " +
                    "smaller matching templates embed into the larger ones, the four-edge matching " +
                    "embeds into the five-edge link, and that link embeds into G."))),
            DescribeRole.Theorem))));
}
