using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class PermanentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The permanent over the rationals", H("The permanent over the rationals"),
        Blocks(
            Paragraph(Text("Specialize the bound for characteristic zero to the rational field.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Permanent.rationalPermanent"),
                H("rationalPermanent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The resulting bound holds for every sufficiently large matrix order and every exact circuit computing its permanent.")))))));
}
