using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedAtThirtyNine18And18Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine18And18";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Masked replay of the distance-26 mixed-section check for occupancy (42, 18, 18) at index 39.",
        H("Mixed-section check for occupancy (42, 18, 18)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-low-residues-distance26-checked-39-18-18"),
                DeclarationHandle.Create(Module + ".checked_39_18_18"),
                H("The occupancy passes the mixed-section check"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("checkSize")), Open, Open,
                    D(4, 2), Comma, Sp, D(1, 8), Comma, Sp, D(1, 8), Close, Close,
                    Sp, Eq, Sp, Operatorname, Grp(F.Id("true"))))),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive")),
                Blocks(Paragraph(Text(
                    "The kernel checks the stored requirements and eligible direction lists, " +
                    "the coverage of the direction and pair-sum masks, and the minority profiles " +
                    "tested with those masks."))),
                DescribeRole.Theorem))));
}
