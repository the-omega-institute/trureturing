using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class CutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Cutting computations\"", H("The paper, section \"Cutting computations\""),
        Blocks(
            Paragraph(Text("Programs, instances, plain instances and sums are those of NS1.Machine and NS1.Accel: an instance is a tree whose first part is a program and whose second part is its argument. The generators of the ring are a table θ.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Cuts.exists_setting"),
                H("exists_setting"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("\"We keep A, H and C₀ of the theorem on cuts at all scales\": what the next section starts from.")))))));
}
