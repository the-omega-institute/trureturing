using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.Witness;

internal sealed class DesidePPTThirdMomentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/deside2026realignedmoments");

    private static readonly Formula Dim = F.Id("d");
    private static readonly Formula Order = F.Id("n");
    private static readonly Formula State = F.Id("rho");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Complexes = Seq(Mathbb, Grp(F.Id("C")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dimension-four PPT state violates the third-order realignment bound.",
        H("Third-order realignment and positive partial transpose"),
        Blocks(
            Describe.Lean(DescribeId.Create("singular-moment"),
                DeclarationHandle.Create(Prefix + "singularMoment"), H("Singular moments"),
                StatementSource.FromAuthor(Disp(SingularMomentFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The index ranges over all row singular values of the native realignment, "
                    + "with multiplicities and zeros included. This is the source's r_n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weak-moment"),
                DeclarationHandle.Create(Prefix + "weakMoment"), H("Weak moments"),
                StatementSource.FromAuthor(Disp(WeakMomentFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Take the real part after tracing the actual matrix power of the native realignment. "
                    + "Appendix A proves the trace is real for a density matrix. This is the source's w_n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("third-order-criterion"),
                DeclarationHandle.Create(Prefix + "criterion"), H("The expression in (D17)"),
                StatementSource.FromAuthor(Disp(CriterionFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The absolute value acts on the weak cubic polynomial. A value above one "
                    + "violates the separability test of Appendix D, equation (D17)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ppt-implication"),
                DeclarationHandle.Create(Prefix + "claim"), H("The universal PPT implication"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section VI asks whether higher-order realignment can outperform PPT. "
                    + "The displayed proposition is the universal bound for (D17) in equal positive "
                    + "finite local dimensions. The two positivity conditions use complex matrix "
                    + "positive semidefiniteness and the repository's second-factor partial transpose."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ppt-separation"),
                DeclarationHandle.Create(Prefix + "result"), H("A dimension-four PPT separation"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimFormula())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "On each local basis {0,1,2,3}, let v be the sum of |11⟩, |22⟩ and |33⟩. "
                        + "Use 189 times the projector on |00⟩, twice the outer product of v with itself, "
                        + "and diagonal weights 4 and 1 on the directed three-cycle and its reverse. "
                        + "Divide the sum by 210. The two rational rectangular Gram factors supply "
                        + "positivity of the state and of its partial transpose.")),
                    Paragraph(Text(
                        "Realignment has scalar sectors 189, 2 with multiplicity six, and 0 with "
                        + "multiplicity six, before division by 210. The remaining three-dimensional "
                        + "row Gram sector is 7 I + 14 J with J the all-ones matrix. Its orthogonal "
                        + "eigenbasis gives singular-value numerators 7 and √7 twice. The actual "
                        + "trace moments and the singular moments give "
                        + "(4496987 + 107410√7) / 4630500, which exceeds one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("deside-kala-cerf-2026-ppt-third-moment"),
                    ResolutionKind.Refuted)))));

    private static Formula SingularMomentFormula()
    {
        var i = F.Id("i");
        var index = Call("Fin", Call("card", ProductIndex()));
        var summand = Power(Call("singularVector", Call("realign", State), i), Order);
        var sum = Seq(new Formula.Subscript(Sum, Typed(i, index)), Sp, summand);
        return OverState(All(Order, Naturals, Equal(Call("singularMoment", State, Order), sum)));
    }

    private static Formula WeakMomentFormula() =>
        OverState(All(Order, Naturals, Equal(Call("weakMoment", State, Order),
            Call("re", Call("trace", Power(Call("realign", State), Order))))));

    private static Formula CriterionFormula()
    {
        var rOne = Call("singularMoment", State, Num(1));
        var rTwo = Call("singularMoment", State, Num(2));
        var rThree = Call("singularMoment", State, Num(3));
        var wOne = Call("weakMoment", State, Num(1));
        var wTwo = Call("weakMoment", State, Num(2));
        var wThree = Call("weakMoment", State, Num(3));
        var weak = Seq(Power(wOne, Num(3)), Sp, Minus, Sp, Product(Product(Num(3), wOne), wTwo),
            Sp, Plus, Sp, Product(Num(2), wThree));
        var expression = Seq(Product(Product(Num(3), rOne), rTwo), Sp, Minus, Sp, Product(Num(2), rThree),
            Sp, Plus, Sp, new Formula.Absolute(weak));
        return OverState(Equal(Call("criterion", State), expression));
    }

    private static Formula ClaimFormula() =>
        All(Dim, Naturals, Imply(new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, Dim),
            All(State, StateType(), Imply(Call("PosSemidef", State),
                Imply(Equal(Call("trace", State), Num(1)),
                    Imply(Call("PosSemidef", Call("partialTranspose", State)),
                        new Formula.Relation(Call("criterion", State),
                            FormulaRelationOperator.LessThanOrEqual, Num(1))))))));

    private static Formula ProductIndex() => Call("Prod", Call("Fin", Dim), Call("Fin", Dim));
    private static Formula StateType() => Call("Matrix", ProductIndex(), ProductIndex(), Complexes);
    private static Formula OverState(Formula body) => All(Dim, Naturals, All(State, StateType(), body));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Typed(Formula variable, Formula type) => Seq(variable, Sp, Colon, Sp, type);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(variable, type), Comma, Sp, Parenthesized(body));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Imply(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula Power(Formula value, Formula exponent) =>
        new Formula.Power(Parenthesized(value), exponent);
    private static Formula Product(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
}
