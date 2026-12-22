using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch;

internal sealed class FoundationsDocument : IScribeDocumentDefinition
{

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Peeling foundations for unimodal compositions.",
        H("Peeling foundations for unimodal compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("main"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Foundations.exists_of_ne_nil"),
                H("Peeling foundations for unimodal compositions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four stopping cases require weak unimodality and inward endpoint comparisons. The peeling trace exists for every nonempty list, and its recorded pairs and residual are unique."))),
                DescribeRole.Theorem))));
}
