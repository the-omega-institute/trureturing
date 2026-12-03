using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraCollapseCapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Endpoint counts give sufficient caps and individual pair factors give obstructions.",
        H("Coefficient bounds for the collapsed polynomial"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-collapsed-coeff-at-cap"),
                DeclarationHandle.Create(Prefix + "exists_collapsed_coeff_at_cap"),
                H("A sufficient cap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A nonzero collapsed coefficient exists if each coordinate cap dominates the number of parts minus " +
                    "one plus the sum of floor((mᵢ − 1)(mⱼ − 1)/2) over the other parts j."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-coeff-le"),
                DeclarationHandle.Create(Prefix + "no_coeff_le"),
                H("A pair-factor obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "If the exponent of any pair factor is greater than twice a uniform cap, no collapsed coefficient " +
                    "under that cap is nonzero."))),
                DescribeRole.Theorem))));
}
