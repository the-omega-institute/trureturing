using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesAxiomDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternation and repeated-entry cancellation reduce the full signed relation to two increasing choices.",
        H("Reduction of the chirotope relation to increasing lists"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("increasing-lists-suffice"),
                DeclarationHandle.Create(Module + ".full_of_increasing"),
                H("Checking the full chirotope relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each increasing five-element choice and increasing seven-element choice, assume the list of "
                            + "signed chirotope products is balanced. Then it is balanced for every ordered five-tuple and "
                            + "ordered seven-tuple. Balanced means every term is zero or both signs occur.")),
                    Paragraph(Text("Reordering either tuple preserves balance. Repeated entries yield zero terms or cancelling "
                            + "terms of opposite signs."))),
                DescribeRole.Theorem))));
}
