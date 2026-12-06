using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Terminal8Part0Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part0.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The batch represents exactly the eligible graph isomorphism classes of its input.",
        H("Eight order8terminal8part0"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part0-terminal8-0"),
                DeclarationHandle.Create(Prefix + "terminal8_0"),
                H("Terminal8 0"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph on this vertex set, representation by the selected batch is equivalent to eligibility at deficit eight and representation by the input batch. The proof checks the individual input rows and transports eligibility across actual graph isomorphisms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part0-terminal8-8"),
                DeclarationHandle.Create(Prefix + "terminal8_8"),
                H("Terminal8 8"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph on this vertex set, representation by the selected batch is equivalent to eligibility at deficit eight and representation by the input batch. The proof checks the individual input rows and transports eligibility across actual graph isomorphisms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part0-terminal8-16"),
                DeclarationHandle.Create(Prefix + "terminal8_16"),
                H("Terminal8 16"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph on this vertex set, representation by the selected batch is equivalent to eligibility at deficit eight and representation by the input batch. The proof checks the individual input rows and transports eligibility across actual graph isomorphisms."))), DescribeRole.Theorem)),
        []));
}
