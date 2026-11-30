using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class PermValiantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine substitutions and the generic permanent", H("Affine substitutions and the generic permanent"),
        Blocks(
            Paragraph(Text("Entries that are affine in one variable, the generic permanent, and circuits under affine substitutions.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermValiant.aeval"),
                H("aeval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Substituting affine polynomials into a circuit costs a factor 5.")))))));
}
