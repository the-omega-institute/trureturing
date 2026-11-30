using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat;

internal sealed class SpaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Formal midpoints", H("Formal midpoints"),
        Blocks(
            Paragraph(Text("A helper for Proposition prop:space (Paper/Curvature.lean): the terms that name the iterated midpoints.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Space.place"),
                H("place"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Where the terms of depth at most `n+1` stand when a new point is added for every pair of terms of depth at most `n`."))), DescribeRole.Definition))));
}
