using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveSlicesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse overlap constrains all three columns of an axial slicing.",
        H("Coupled slice losses and the six-point obstruction"),
        Blocks(
            Claim("sectionRange_le_transverseLoss", "The range of the section sizes",
                "For three finite sections the largest size minus the smallest size is a lower bound for their cyclic transverse loss."),
            Claim("column_ranges_le_transverseLoss", "The sum of the ranges across three columns",
                "Slice all three sections along the same horizontal axis. In each of the three columns, subtract the smallest section size from the largest. The sum of those three differences is at most the transverse loss."),
            Claim("compressed_only_pattern_of_product", "The remaining aligned loss pattern",
                "An aligned set in a rank-four ternary grid times ℤ/3ℤ has section sizes (81 − m, u, v) with m ≤ 40 and u ≤ v ≤ 40. If all four horizontal coordinate losses and the transverse unit loss are at most 24, some common compression sequence preserves the sizes and yields coordinate downsets. It forces sizes (42, 18, 18), total losses (39, 27, 27), and directional triples consisting of (21, 0, 0) and three copies of (6, 9, 9)."),
            Claim("exceptional_downsets_impossible", "The six-point obstruction",
                "An eighteen-point coordinate downset cannot have losses zero, nine, nine and nine along its four axes. The zero-loss axis has three identical six-point slices. A slice would have loss three in all three remaining directions. Its ordered sizes along one axis must be (0, 3, 3) or (1, 1, 4). In the first case the other losses are even. In the second the slices of sizes one, one and four contribute exactly two, two and four to the remaining loss, which would have to be six."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
