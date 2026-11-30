using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.CaseI;

internal sealed class CubeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The points u/2, u ∈ {-1,0,1}^k, of the cube", H("The points u/2, u ∈ {-1,0,1}^k, of the cube"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/CaseI/Cube.dist_half_neg"),
                H("dist_half_neg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Opposite vertices of the cube have the distance √k.")))))));
}
