using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeCutCoordinatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When total weights agree, changing the cyclic cut translates the inclusive prefix height by its value at the cut.",
        H("Cyclic cut coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-cut-coordinates-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates.height_cutWord"),
                H("Cyclic cut coordinates"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("height"), [new Formula.Apply(F.Id("cutWord"), [F.Id("c"), F.Id("u")]), new Formula.Apply(F.Id("cutWord"), [F.Id("c"), F.Id("v")]), F.Id("t")]), Sp, Eq, Sp, Seq(new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), new Formula.Apply(F.Id("cutPosition"), [F.Id("c"), F.Id("t")])]), Sp, Minus, Sp, new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("c")]))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n be positive and u and v be binary words on Fin n of equal weight. The cut c and the new position t belong to Fin n. The cutPosition map sends the new position to its original coordinate. Equal total weights ensure that the prefix-count difference agrees across the wrap, which gives the translated height."))),
                DescribeRole.Theorem))));
}
