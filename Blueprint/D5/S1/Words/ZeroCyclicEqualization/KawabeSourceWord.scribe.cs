using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeSourceWordDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic list of zero-gap counts characterizes rotation for words of positive weight.",
        H("Rotations and zero-gap lists"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-source-word-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeSourceWord.rotation_iff_gapZeros"),
                H("Rotations and zero-gap lists"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Open, Seq(Open, Seq(Exists, Sp, F.Id("s"), Comma, Sp, Seq(Open, new Formula.Apply(F.Id("RotationBy"), [F.Id("u"), F.Id("v"), F.Id("s")]), Close)), Close), Close), Sp, Iff, Sp, Seq(Open, Seq(Open, Seq(Exists, Sp, F.Id("r"), Comma, Sp, Seq(Open, Seq(Open, Seq(Forall, Sp, F.Id("i"), Comma, Sp, Seq(Open, Seq(new Formula.Apply(F.Id("gapZeros"), [F.Id("w"), F.Id("u"), F.Id("i")]), Sp, Eq, Sp, new Formula.Apply(F.Id("gapZeros"), [F.Id("w"), F.Id("v"), Seq(F.Id("i"), Sp, Plus, Sp, F.Id("r"))])), Close)), Close), Close)), Close), Close)))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n and w be positive and let u and v be binary words of length n, both of weight w. The shift s ranges over original cyclic positions. The gap indices i and r range over Fin w, with addition taken modulo w. Each gap count records zeros after its indexed one up to the next one. Equality of shifted gap lists reconstructs the corresponding cyclic rotation."))),
                DescribeRole.Theorem))));
}
