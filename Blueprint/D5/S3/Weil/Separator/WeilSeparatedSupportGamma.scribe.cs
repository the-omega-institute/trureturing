using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class WeilSeparatedSupportGammaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The native gamma form has a quantitative floor on finitely many separated support cells.",
        H("Separated support and the native gamma form"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("separated-support-gamma-lower"),
                DeclarationHandle.Create("D5/S3/Weil/Separator/WeilSeparatedSupportGamma.separated_support_gamma_lower"),
                H("A width and separation bound"),
                StatementSource.FromAuthor(TheoremStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let C be a finite set of real centers separated by at least h>0, and let "
                        + "0≤2e≤h. The even smooth compactly supported complex test f vanishes "
                        + "outside the union of [c-e,c+e]. "
                        + "Write M for its squared L2 mass and E for its native positive-shift "
                        + "archimedean jump energy. The native gamma form is cM+E, where "
                        + "c is the native archimedean constant. Its lower bound depends on h and e, "
                        + "with no restriction on the number or total diameter of cells.")),
                    Paragraph(Text(
                        "Use the first thirty-two positive exponential layers of the native gamma "
                        + "kernel, with rates a(j)=2j+1/2 for 0≤j<32. Their one-sided tail beyond e "
                        + "is T(e)=sum exp(-a(j)e)/a(j). Each layer is integrable, and the finite "
                        + "geometric sum is dominated by the native density at every positive distance. "
                        + "The inequality exp(-t)≥1-t gives 2T(e)≥H-64e, where "
                        + "H=sum 4/(4j+1)≥192/25. The native radial kernel is assigned infinity at "
                        + "zero, so the tail comparison includes e=0 without asserting a false "
                        + "pointwise comparison with the totalized real density at zero.")),
                    Paragraph(Text(
                        "The separated-cell energy bound gives four times (1-2e/h)T(e)M in the "
                        + "full ordered-pair energy. That energy is exactly 2E; both exterior cross "
                        + "sectors are retained. Convert the nonnegative extended comparison to real "
                        + "arithmetic before using H-64e, which can be negative. Finally c≥-549/100 "
                        + "gives the displayed lower bound. This also covers empty support and the "
                        + "boundary 2e=h.")),
                    Paragraph(Text(
                        "For h=2/3 and e=1/130 the coefficient is 129439/84500, which is "
                        + "3/2+2689/84500. Supports with smaller halfwidth lie in these same wider "
                        + "cells and obey this bound as well. The five dyadic centers from -2 log 2 "
                        + "to 2 log 2 have the required separation because log 2>2/3. "
                        + "For even tests in this five-cell family, a prime ceiling and the nonnegative pole term "
                        + "would combine with the gamma margin to give Weil coercivity. For general "
                        + "finite cell families, full positivity also requires control of the combined "
                        + "pole and prime terms. This unconditional gamma "
                        + "estimate does not establish positivity on all Weil tests."))),
                DescribeRole.Theorem)),
        []));

    private static Formula TheoremStatement()
    {
        Formula f = F.Id("f"), centers = F.Id("C"), h = F.Id("h"), e = F.Id("e");
        Formula c = F.Id("c"), d = F.Id("d"), x = F.Id("x");
        Formula separated = ForAll([Bound("c", Call("Real")), Bound("d", Call("Real"))],
            Implies(All(Member(c, centers), Member(d, centers),
                new Formula.Relation(c, FormulaRelationOperator.NotEqual, d)),
                Le(h, Call("abs", Subtract(c, d)))));
        Formula occupied = Exists([Bound("c", Call("Real"))],
            All(Member(c, centers), Member(x, Call("Icc", Subtract(c, e), Add(c, e)))));
        Formula support = ForAll([Bound("x", Call("Real"))],
            Implies(new Formula.Not(occupied),
                new Formula.Relation(new Formula.Apply(f, [x]), FormulaRelationOperator.Equal, D(0))));
        Formula fraction = Subtract(D(1), new Formula.Fraction(Multiply(D(2), e), h));
        Formula tail = Subtract(new Formula.Fraction(D(1,9,2), D(2,5)), Multiply(D(6,4), e));
        Formula coefficient = Subtract(Multiply(fraction, tail),
            new Formula.Fraction(D(5,4,9), D(1,0,0)));
        Formula mass = Call("l2Mass", f);
        Formula conclusion = Le(Multiply(coefficient, mass),
            Add(Multiply(Call("archimedeanConstant"), mass), Call("archimedeanJumpEnergy", f)));
        Formula assumptions = All(Lt(D(0), h), Le(D(0), e), Le(Multiply(D(2), e), h),
            separated, support);
        return Disp(ForAll([Bound("f", Call("WeilTestFunction")),
            Bound("C", Call("Finset", Call("Real"))), Bound("h", Call("Real")),
            Bound("e", Call("Real"))], Implies(assumptions, conclusion)));
    }

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula Exists(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists, [.. variables], body);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Member(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (int i = clauses.Length - 2; i >= 0; --i)
            result = new Formula.Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
