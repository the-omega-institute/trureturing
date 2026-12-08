using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveMixedCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveMixedCertificate";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coupled check for three occupancies and their directional loss triples.",
        H("The mixed-orbit occupancy and loss constraints"),
        Blocks(
            Claim("sections_complete", "Completeness of the ordered slice list",
                "Three nondecreasing slice sizes at most 27, with largest minus smallest at most 24 and total section charge at most T, appear together with their spread in the section list at their mass and charge budget T."),
            Claim("only_pattern", "The exceptional row and its axes",
                "The occupancies have the form (81 − m, u, v) with m ≤ 40 and u ≤ v ≤ 40. Four admissible directional triples cover the three section profile lower bounds. Their admissibility implies an occupancy spread of at most 24 and a total charge of at most 96. The check forces occupancies (42, 18, 18) and total section losses (39, 27, 27). The four directional triples are a permutation of (21, 0, 0) and three copies of (6, 9, 9). Each directional admissibility test uses the three rank-three profiles and the sum of the column spreads."),
            Claim("rank_two_small", "Rank-two costs for volumes one and four",
                "For a nondecreasing triple of natural numbers, the spread plus the number of entries equal to one or two is exactly two at total mass one and exactly four at total mass four."),
            Claim("six_point_slice", "Six points with spread three",
                "An ordered triple of natural numbers is nondecreasing with sum six and largest minus smallest equal to three exactly when it is (0, 3, 3) or (1, 1, 4)."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
