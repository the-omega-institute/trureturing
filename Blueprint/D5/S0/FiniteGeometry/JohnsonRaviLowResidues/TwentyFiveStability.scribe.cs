using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveStabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every additional low-loss shift preserves the majority rounding.",
        H("Rank-four majority stability under loss at most twenty-four"),
        Blocks(
            Claim("majority_stable_of_cap24", "Ambient stability of majority rounding",
                "Let B be a finite set in a ternary vector space. If four independent shifts and a further shift a each have loss at most 24, translation by a preserves the majority rounding of B in cosets of the span of the four shifts.",
                "A shift outside the span transports an orbit to the aligned rank-five product. A change in majority status gives mixed sections, and complementation and relabeling orient the three sections while preserving the loss bounds. Simultaneous compression then forces an eighteen-point section with directional losses zero, nine, nine and nine. Its zero-loss direction would produce a six-point downset with loss three in all three remaining directions."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
