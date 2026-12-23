using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveCompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compression preserves all three sizes and weakly decreases the horizontal and transverse losses.",
        H("Simultaneous coordinate compression of ternary sections"),
        Blocks(
            Claim("basisLoss_eq_sum_axes", "The sum of the coordinate losses",
                "For a finite set in a ternary coordinate grid, its basis loss is the sum of its directed shift losses along the standard coordinate vectors."),
            Claim("exists_coordinateDownsets", "Simultaneous compression to downsets",
                "For any three sections, a common sequence of coordinate compressions makes each section a downset in the coordinate representatives 0, 1 and 2. Each section keeps its size, each coordinate loss of each section weakly decreases, and every pairwise section intersection weakly increases. The transverse loss weakly decreases. Among all finite sequences of common compressions, the resulting triple minimizes the sum of coordinate weights."),
            Claim("sum_axisLoss_productSections", "The horizontal loss of a product set",
                "For a subset of a ternary coordinate grid times ℤ/3ℤ, the loss of a horizontal coordinate shift is the sum of that coordinate loss across its three sections."),
            Claim("transverseLoss_productSections", "The transverse loss of a product set",
                "For a subset of a ternary coordinate grid times ℤ/3ℤ, its cyclic section loss equals the directed loss of the unit shift in the last factor."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
