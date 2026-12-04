using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedRowsThirtyNineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRowsThirtyNine";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mixed-section certificate for index 39.",
        H("Mixed-section certificate for index 39"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-low-residues-distance26-checked-39-through-39"),
                DeclarationHandle.Create(Module + ".checked_39_through_39"),
                H("The bounded occupancy checks"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("m"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    D(3, 9), Sp, Leq, Sp, F.Id("m"), Sp, Land, Sp,
                    F.Id("m"), Sp, Leq, Sp, D(3, 9), Sp, Rightarrow, Sp,
                    Operatorname, Grp(F.Id("all")), Open,
                    Operatorname, Grp(F.Id("occupancies")), Open, F.Id("m"), Close, Comma, Sp,
                    Operatorname, Grp(F.Id("checkSize")), Close, Sp, Eq, Sp,
                    Operatorname, Grp(F.Id("true"))))),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive")),
                Blocks(Paragraph(Text(
                    "The result verifies the cap-25 mixed-section check on every generated occupancy at index 39. " +
                    "The fourteen blocks concatenate to the generated list of 83 occupancies. " +
                    "The quick filter leaves eleven occupancies, each covered by a masked replay proof."))),
                DescribeRole.Theorem))));
}
