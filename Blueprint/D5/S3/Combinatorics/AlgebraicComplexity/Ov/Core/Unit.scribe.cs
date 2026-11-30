using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class UnitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit tensors and wires", H("Unit tensors and wires"),
        Blocks(
            Paragraph(Text("Relations between unit tensors, whose legs may be at any parties, also several at one party, and between wires. They are what the proof of Lemma lem:exponents (`Paper/Tensors.lean`) uses.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Unit.unit_le"),
                H("unit_le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("F of a unit tensor that has a leg is at most its size.")))))));
}
