using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeHeightRangeOneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In the one-mismatch case, the two designated edges cannot simultaneously use both extreme endpoints of a full-range potential.",
        H("One mismatch and extreme potential endpoints"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-height-range-one-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne.one_mismatch_not_both_extreme"),
                H("One mismatch and extreme potential endpoints"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Seq(Open, Seq(Seq(new Formula.Apply(F.Id("tail"), [F.Id("G"), F.Id("a")]), Sp, Eq, Sp, F.Id("b")), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("head"), [F.Id("G"), F.Id("z")]), Sp, Eq, Sp, F.Id("s"))), Close)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n be positive and j≥1. Let the two words have weight j+1, r be an offset in Fin (j+1), and G be their aligned graph at r. Suppose G is strongly connected, phi is a unit integer potential with phi(b)−phi(s)=j, and no edge has tail b and head s. The set onlyOnes(v,u) of positions with a one only in v has cardinality one. Take a in onlyOnes(u,v) and z in onlyOnes(v,u). The four-edge counting argument rules out the displayed simultaneous endpoint conditions."))),
                DescribeRole.Theorem))));
}
