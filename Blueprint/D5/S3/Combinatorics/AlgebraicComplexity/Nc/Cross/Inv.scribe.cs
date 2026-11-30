using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class InvDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inversion `x ↦ 1/x` exchanges `b` and `d`: the multipliers", H("Inversion `x ↦ 1/x` exchanges `b` and `d`: the multipliers"),
        Blocks(
            Paragraph(Text("Definitions for the step \"Reflection\" of the proof of Proposition prop:identity (Paper/Identity.lean).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Inv.enW"),
                H("enW"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The energy of a word."))), DescribeRole.Definition))));
}
