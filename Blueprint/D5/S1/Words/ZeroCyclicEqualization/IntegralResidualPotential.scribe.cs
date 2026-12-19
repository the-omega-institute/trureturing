using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class IntegralResidualPotentialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An optimal integral flow on a strongly connected finite labelled graph admits a normalized unit potential.",
        H("Optimal integral flow and residual potential"),
        Blocks(
            Describe.Lean(DescribeId.Create("integral-residual-potential-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential.optimal_potential"),
                H("Optimal integral flow and residual potential"),
                StatementSource.FromAuthor(Disp(Seq(Open, Seq(Exists, Sp, F.Id("dist"), Comma, Sp, F.Id("phi"), Comma, Sp, F.Id("s"), Comma, Sp, Seq(Open, Seq(new Formula.Apply(F.Id("ShortestCosts"), [F.Id("G"), F.Id("f"), F.Id("root"), F.Id("dist")]), Sp, Land, Sp, Seq(Open, Seq(Forall, Sp, F.Id("v"), Comma, Sp, Seq(Open, Seq(new Formula.Apply(F.Id("phi"), [F.Id("v")]), Sp, Eq, Sp, Seq(new Formula.Apply(F.Id("dist"), [F.Id("v")]), Sp, Minus, Sp, new Formula.Apply(F.Id("dist"), [F.Id("s")]))), Close)), Close), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("phi"), [F.Id("s")]), Sp, Eq, Sp, D(0)), Sp, Land, Sp, Seq(Open, Seq(Forall, Sp, F.Id("v"), Comma, Sp, Seq(Open, Seq(Seq(D(0), Sp, Leq, Sp, new Formula.Apply(F.Id("phi"), [F.Id("v")])), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("phi"), [F.Id("v")]), Sp, Leq, Sp, Seq(Seq(Lvert, Sp, F.Id("V"), Sp, Rvert), Sp, Minus, Sp, D(1)))), Close)), Close), Sp, Land, Sp, new Formula.Apply(F.Id("UnitPotential"), [F.Id("G"), F.Id("phi")]), Sp, Land, Sp, Seq(Open, Seq(Forall, Sp, F.Id("e"), Comma, Sp, Seq(Open, Seq(Open, Seq(Seq(Open, Seq(D(0), Sp, Lt, Sp, new Formula.Apply(F.Id("f"), [F.Id("e")])), Close), Sp, Implies, Sp, Seq(Open, Seq(Seq(new Formula.Apply(F.Id("phi"), [new Formula.Apply(F.Id("head"), [F.Id("G"), F.Id("e")])]), Sp, Minus, Sp, new Formula.Apply(F.Id("phi"), [new Formula.Apply(F.Id("tail"), [F.Id("G"), F.Id("e")])])), Sp, Eq, Sp, D(1)), Close)), Close), Close)), Close), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("cost"), [F.Id("f")]), Sp, Eq, Sp, Seq(new Formula.Subscript(Sum, F.Id("v")), Sp, new Formula.Apply(F.Id("d"), [F.Id("v")]), Sp, Cdot, Sp, new Formula.Apply(F.Id("phi"), [F.Id("v")])))), Close)), Close))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let G have finite decidable vertex and edge types V and E and be strongly connected. Let d be an integer balance and f an optimal integer flow with balance d. Fix a root vertex. The functions dist and phi map V to the integers and s is a vertex. ShortestCosts records residual distances, with forward arcs of cost one and reverse arcs of cost minus one when the flow is positive. UnitPotential bounds head minus tail by one along every labelled edge. The normalized potential has range at most |V|−1, is tight on positive-flow edges, and its demand pairing equals the flow cost."))),
                DescribeRole.Theorem))));
}
