using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKSharedQuotientDataDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKSharedQuotientData";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Packed class and representative pages for the checked shared SK control quotient.",
        H("Shared control quotient data"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("class-page"),
                DeclarationHandle.Create($"{Module}.classPage"),
                H("Class pages by original control ID"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each page packs up to 128 class entries in 12-bit slots, "
                    + "starting at the least significant end. The value 4095 marks an absent state."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("representative-page"),
                DeclarationHandle.Create($"{Module}.repPage"),
                H("Representative pages by class ID"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each page packs up to 128 original control IDs in 16-bit "
                    + "slots. The shared loop checks the representatives against the original "
                    + "controller before it uses the quotient."))),
                DescribeRole.Definition))));
}
