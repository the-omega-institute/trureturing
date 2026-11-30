using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class LaurentSystemResidueChartDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.";
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);

    private static Formula Transition()
    {
        Formula e = Id("e"), u = Id("u"), w = Id("w"), i = Id("i");
        Formula rat = F.Seq(F.Mathbb, F.Grp(Id("Q")));
        Formula flip = F.Seq(F.Neg, F.Sp, e);
        Formula Block(Formula index) => Call("ratioBlock", u, w, index);
        Formula Positive(Formula value) => F.Seq(Num(0), F.Lt, value);
        Formula hypotheses = And(Positive(u), And(Positive(w),
            And(Call("Res", u, Call("inputU", e)), Call("Res", w, Call("inputW", e)))));
        Formula outputs = And(Call("Res", Block(Num(5)), Call("inputU", flip)),
            And(Call("Res", Multiply(Num(2), Block(Num(6))), Call("inputW", flip)),
                And(All("i", Call("Fin", Num(5)),
                        Equal(Call("valTwo", Block(i)), Call("ratioVals", e, i))),
                    All("i", Call("Fin", Num(6)),
                        Equal(Call("valTwo", Add(Num(4), Block(i))), Call("shiftVals", e, i))))));
        return All("e", Id("Bool"), All("u", rat, All("w", rat,
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, outputs))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five-step residue transition for Svinin's rational ratio map.",
        H("Uniform residues for the ratio recurrence"),
        Blocks(
            Definition("step", "Ratio update",
                "For consecutive ratios v and w the next ratio is (4w + 2)/(vw(w + 4))."),
            Definition("Res", "Rational residue modulo 8",
                "Res(q,r) means there are integers a and b with q = a/b, b odd, "
                + "and a congruent to rb modulo 8."),
            Definition("ratioBlock", "Ratio block",
                "Start at u and w/2 and iterate the ratio update. The block is indexed from zero."),
            Definition("inputU", "First input residue",
                "The required residue of u is 1 when the Boolean chart label is true and 3 when it is false."),
            Definition("inputW", "Second input residue",
                "The required residue of w is 3 when the chart label is true and 1 when it is false."),
            Definition("ratioVals", "Ratio valuations",
                "In index order from 0 through 4 the entries are (0, −1, 5, −5, 2) for true "
                + "and (0, −1, 4, −4, 2) for false."),
            Definition("shiftVals", "Valuations after adding four",
                "In index order from 0 through 5 the entries are (0, −1, 2, −5, 4, 0) for true "
                + "and (0, −1, 2, −4, 3, 0) for false."),
            Describe.Lean(DescribeId.Create("svinin-chart-transition"), DeclarationHandle.Create(Prefix + "chart_transition"),
                H("Five-step transition and valuations"), StatementSource.FromAuthor(F.Disp(Transition())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here valTwo is the 2-adic valuation on the rationals. "
                        + "For any positive rational inputs with the required residues, the pair consisting "
                        + "of ratio 5 and twice ratio 6 has the opposite chart's residues. "
                        + "The listed ratio and shifted valuations hold throughout their respective index ranges.")),
                    Paragraph(Text("Factored rational identities express ratios 2 through 6 using polynomials "
                        + "in the two inputs. In particular ratio 2 equals "
                        + "8(w + 1)/(uw(w + 8)). The denominator is a 2-adic unit, while w + 1 "
                        + "has valuation 2 when w has residue 3 and valuation 1 when w has residue 1. "
                        + "This gives valuation 5 or 4 at index 2 uniformly in the positive rational inputs."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("svinin-chart-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Definition);
}
