using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedAtThirtyNine19And19Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtThirtyNine19And19";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Masked replay of the distance-26 mixed-section check for occupancy (42, 19, 19) at index 39.",
        H("Mixed-section check for occupancy (42, 19, 19)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-low-residues-distance26-checked-39-19-19"),
                DeclarationHandle.Create(Module + ".checked_39_19_19"),
                H("The occupancy passes the mixed-section check"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("checkSize")), Open, Open,
                    D(4, 2), Comma, Sp, D(1, 9), Comma, Sp, D(1, 9), Close, Close,
                    Sp, Eq, Sp, Operatorname, Grp(F.Id("true"))))),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive")),
                Blocks(Paragraph(Text(
                    "The kernel checks the stored requirements and eligible direction lists, " +
                    "the coverage of the direction and pair-sum masks, and the minority profiles " +
                    "tested with those masks."))),
                DescribeRole.Theorem))));
}
