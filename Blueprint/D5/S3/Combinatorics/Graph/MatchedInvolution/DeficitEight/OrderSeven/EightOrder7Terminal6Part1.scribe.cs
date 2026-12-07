using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderSeven;

internal sealed class EightOrder7Terminal6Part1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part1.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eligible graph isomorphism class coverage at order seven and edge count 6.",
        H("Eight order7terminal6part1"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7terminal6part1-terminal6-16"),
                DeclarationHandle.Create(Prefix + "terminal6_16"),
                H("Terminal6 16"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph on this vertex set, representation by the selected batch is equivalent to eligibility at deficit eight and representation by the input batch. The proof checks the individual input rows and transports eligibility across actual graph isomorphisms."))), DescribeRole.Theorem)),
        []));
}
