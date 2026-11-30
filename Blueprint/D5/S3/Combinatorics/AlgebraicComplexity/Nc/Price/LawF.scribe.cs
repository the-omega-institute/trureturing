using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class LawFDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Identities with slots of one bit", H("Identities with slots of one bit"),
        Blocks(
            Paragraph(Text("The identities `WireId` in the form of `Nc.G.Law` (slots of one bit, all roles see all copies).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/LawF.bitId"),
                H("bitId"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Wires of several bits are several wires of one bit.")))))));
}
