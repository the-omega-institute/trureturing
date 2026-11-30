using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class HeavyProgDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, proof of Proposition prop:pieces: \"Part (d) gives the last claim\"", H("The paper, proof of Proposition prop:pieces: \"Part (d) gives the last claim\""),
        Blocks(
            Paragraph(Text("From the parents and the loads, the pieces are computed by binary operations.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/HeavyProg.piece_prog"),
                H("piece_prog"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The program of the pieces.")))))));
}
