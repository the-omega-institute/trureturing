using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeResidualPotentialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full-range unit potential bounds common-one heights and constrains possible closing edges.",
        H("Extremal potentials and common-one heights"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-residual-potential-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential.commonOne_heights_of_extremal_potential"),
                H("Extremal potentials and common-one heights"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Seq(Lvert, Sp, Seq(new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("z")]), Sp, Minus, Sp, new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("a")])), Sp, Rvert), Sp, Leq, Sp, D(1)), Sp, Land, Sp, Seq(Open, Seq(Forall, Sp, F.Id("close"), Comma, Sp, Seq(Open, Seq(Open, Seq(Seq(Open, Seq(new Formula.Apply(F.Id("tail"), [F.Id("G"), F.Id("close")]), Sp, Eq, Sp, F.Id("b")), Close), Sp, Implies, Sp, Seq(Open, Seq(Open, Seq(Seq(Open, Seq(new Formula.Apply(F.Id("head"), [F.Id("G"), F.Id("close")]), Sp, Eq, Sp, F.Id("s")), Close), Sp, Implies, Sp, Seq(Open, Seq(new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("z")]), Sp, Eq, Sp, new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("a")])), Close)), Close), Close)), Close), Close)), Close)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("For words u and v of length n and weight k+1, let G be the position-labelled graph at the given natural shift, assumed strongly connected. Let phi be a unit integer potential on Fin (k+1) with phi(b)−phi(s)=k. Both words have a one at a and z. The first inequality follows from an extremal Hamiltonian path selecting distinct gaps. For each original position close, an edge from b to s would close this path and force the two common-one heights to coincide."))),
                DescribeRole.Theorem))));
}
