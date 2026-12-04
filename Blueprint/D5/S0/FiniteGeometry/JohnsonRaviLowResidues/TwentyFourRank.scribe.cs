using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFourRankDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted rank bound on horizontal overlaps of the two edit signs.",
        H("Horizontal overlap from a minimum-weight independent family"),
        Blocks(
            Claim("weight_le_of_notMem_span_omitting", "The weight of an admissible replacement",
                "Replacing one basis member preserves independence when the new vector lies outside the span of the unchanged members. Minimum total weight then forces the replacement to have at least the weight of the omitted member."),
            Claim("live_horizontal_rank_overlap", "A joint overlap bound for selected fibers",
                "Choose a minimum-total-loss independent family of four shifts from L. Let c be its maximum loss and let P be a lower bound on its total loss. Below a threshold v≤c, the candidates lie in the span of the chosen family members below v. There are at most three such members, and each costs at least c−v+1 from the total deficit 4c−P.",
                "Index the horizontal fibers of the two edit signs together. For a selected subfamily, count the levels of the ambient loss above the modular baseline and the mass of the omitted fibers. The resulting rank deficit reduces the overlap bound on the selected fibers. The squared sizes of the omitted fibers bound their within-fiber pairs."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
