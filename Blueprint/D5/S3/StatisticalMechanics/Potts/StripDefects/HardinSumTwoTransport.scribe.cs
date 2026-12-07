using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.StripDefects;

internal sealed class HardinSumTwoTransportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal sum-two defects in labelled HDA strips.",
        H("Alternate-column transport and boundary counts"),
        Blocks(
            Paragraph(Text("Lean indices n and k give height n+1 and width k+1. Colours are the three elements "
                + "of Fin 3, with their natural values 0, 1 and 2. Each array is counted with its original labels.")),
            Paragraph(Text("The Name fields of R. H. Hardin's A269035 and A269052 specify exactly one and at most one sum-two "
                + "bond, respectively. A269033 and A269050 are the width-six specializations. The first-row "
                + "and first-column Formula fields give the recurrences. These entries are pinned by the "
                + "OEIS data revision 49db7744e1fdbefbe376d1d018370c017d4c288b.")),
            Def("horizontal", "Horizontal bonds in a row",
                "For each j in Fin k, the ordered column pair is j.castSucc, j.succ."),
            Def("diagonals", "Both diagonals across consecutive rows",
                "The first coordinate indexes the earlier row. The second indexes the next row. "
                + "Each horizontal column pair contributes both its original order and its reverse. "
                + "The membership proof identifies precisely the forward bonds of stripGraph true."),
            Def("sumTwoDefects", "Sum-two bonds in an array",
                "The row recursion counts in-row horizontal bonds and both diagonals between every pair "
                + "of consecutive rows. Each bond contributes one exactly when its natural endpoint values sum to two."),
            Def("sumTwoCount", "Labelled arrays at an exact budget",
                "Filter all arrays by equality of sumTwoDefects with the prescribed budget."),
            Def("sumTwoAtMostOne", "Labelled arrays with at most one defect",
                "Filter all arrays by the bound sumTwoDefects ≤ 1."),
            Result("transport", "Transport to equal-colour defects", TransportFormula(),
                "At zero-based even columns the colour involution replaces a by 2−a. Every bond crosses "
                + "column parity, so the same bond is sum-two before the flip exactly when its colours "
                + "agree after the flip. The bijection preserves every exact budget. Zero equal-colour "
                + "defects give the proper graph colourings, which contribute the budget-zero part of the at-most-one count."),
            Result("width_one", "Width-one counts", WidthFormula(),
                "A strip of width one has no HDA bonds. All 3^(n+1) arrays qualify for the at-most-one count, "
                + "including the singleton boundary with counts zero and three."),
            Result("one_row", "One-row closed forms", RowFormula(),
                "At width w≥2 the counts are 3(w−1)2^(w−2) and 3(w+1)2^(w−2). After the first colour, "
                + "there is one next colour giving a sum of two and two next colours avoiding that sum."),
            Result("one_row_recurrence", "One-row recurrence", RecurrenceFormula(),
                "For each sequence and each width w≥3, the recurrence is s(w)=4s(w−1)−4s(w−2). "
                + "The proof includes width three with the singleton boundary."))));

    private static DocumentBlock Def(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Result(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula TransportFormula()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var d = F.Id("d");
        var equal = Call("DefectTransfer.literalCount", Call("horizontal", k),
            Call("diagonals", k), d, Add(n, D(1)));
        var proper = Call("Nat.card", Call("stripGraph.Coloring", Call("true"), n, k, Call("Fin", D(3))));
        return All(n, All(k, And(
            Seq(Open, All(d, Equal(Call("sumTwoCount", n, k, d), equal)), Close),
            Equal(Call("sumTwoAtMostOne", n, k), Add(proper, Call("sumTwoCount", n, k, D(1)))))));
    }

    private static Formula WidthFormula()
    {
        var n = F.Id("n");
        return All(n, And(Equal(Call("sumTwoCount", n, D(0), D(1)), D(0)),
            Equal(Call("sumTwoAtMostOne", n, D(0)), new Formula.Power(D(3), Add(n, D(1))))));
    }

    private static Formula RowFormula()
    {
        var k = F.Id("k");
        var width = Add(k, D(1));
        var power = new Formula.Power(D(2), k);
        return All(k, And(
            Equal(Exact(width), Mul(Mul(D(3), Add(k, D(1))), power)),
            Equal(AtMost(width), Mul(Mul(D(3), Add(k, D(3))), power))));
    }

    private static Formula RecurrenceFormula()
    {
        var k = F.Id("k");
        Formula Recurrence(Func<Formula, Formula> s) => Equal(s(Add(k, D(2))),
            new Formula.Binary(Mul(D(4), s(Add(k, D(1)))), FormulaBinaryOperator.Subtract, Mul(D(4), s(k))));
        return All(k, And(Recurrence(Exact), Recurrence(AtMost)));
    }

    private static Formula Exact(Formula k) => Call("sumTwoCount", D(0), k, D(1));
    private static Formula AtMost(Formula k) => Call("sumTwoAtMostOne", D(0), k);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Equal(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula All(Formula x, Formula body) => Seq(Forall, Sp, x, Colon, Sp, Call("Nat"),
        Comma, Sp, Seq(Open, body, Close));
    private static Formula Call(string name, params Formula[] args)
    {
        var head = Seq(name.Split('.').SelectMany((part, i) => i == 0
            ? new[] { Seq(Operatorname, Grp(F.Id(part))) }
            : new[] { Dot, Seq(Operatorname, Grp(F.Id(part))) }).ToArray());
        return args.Length == 0 ? head : new Formula.Apply(head, [.. args]);
    }
}
