using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagUniversalNumberingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Executable numbering for the four-track alphabet and a supplied closed list of source labels.",
        H("Numbering the native interpreter"),
        Blocks(
            Paragraph(Text("Each native cell contains a bottom marker and four optional track symbols. "
                + "Each optional symbol has five possibilities. Thus two times five to the fourth gives "
                + "1250 codes. A supplied closed list of native labels gives the finite control "
                + "numbering. Repeated labels use their first index.")),
            Theorem("alphabet_blank", "The blank has code zero",
                "The alphabet equivalence sends the native blank to zero in the finite alphabet of "
                + "1250 symbols."),
            Theorem("LabelList.starts_exactly", "The numbered start is the supplied start",
                "For a closed list of labels containing the native start, reading the list at the "
                + "numbered start index returns that original label."),
            Theorem("LabelList.step_exactly", "Every numbered transition is the original transition",
                "At any position in the closed list and on any native cell, number the cell, execute "
                + "the numbered transition, and read its next label from the list. The optional result "
                + "equals the original transition with its tape instruction numbered. Both sides retain "
                + "the undefined transition as absence."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitaguniversalnumbering-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
