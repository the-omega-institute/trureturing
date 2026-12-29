using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule;

internal sealed class CompletionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A balanced hidden encoding and a two-valued initial outer table determine a nearest realization of every nonconstant single-hole completion.",
        H("Nearest realizations of the single-hole completions"),
        Blocks(
            Describe.Lean(DescribeId.Create("nearest-withheld-completion"),
                DeclarationHandle.Create(Owner + "Model.target_nearest"), H("The nearest orientation of each nonconstant completion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each initial hidden table uses both bits equally often, and the omitted input uses the all-true address. The displayed label is a fixed unit vector. The initial outer table is that vector off the omitted address, with one further zero address in the singleton-output case.")),
                    Paragraph(Text("When the omitted label differs from the displayed label, every realizing hidden table separates the omitted coordinate value from the other values in that block. With the omitted coordinate encoded as true, this costs half the row count minus one. The other orientation costs two further hidden edits. The full product reaches every address. Moving the exceptional output from a zero address to a unit-vector address cannot reduce the outer distance by the Hamming triangle inequality. Thus the chosen orientation attains the unique nearest realization."))),
                DescribeRole.Theorem)),
        []));
}
