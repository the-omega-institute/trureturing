using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeCommonExtremaUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual-potential slack gives the second upper product.",
        H("Upper bound when both extrema have common ones"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-common-extrema-upper-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper.zeroCyclicCost_le_of_common_extrema"),
                H("Upper bound when both extrema have common ones"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("zeroCyclicCost"), [F.Id("u"), F.Id("v")]), Sp, Leq, Sp, Seq(Seq(Open, Seq(F.Id("n"), Sp, Minus, Sp, F.Id("w")), Close), Sp, Cdot, Sp, Seq(Open, Seq(F.Id("w"), Sp, Minus, Sp, D(2)), Close))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n be positive, w≥2, and let u and v be distinct binary words on Fin n of equal weight w. Let a be a minimum of the inclusive height and z a maximum, with both bits equal to one at each of a and z. The bound uses natural subtraction and is included in WithTop of the naturals. A short potential range already suffices. At full range the extremal Hamiltonian order and mismatch count force slack at least n−w."))),
                DescribeRole.Theorem))));
}
