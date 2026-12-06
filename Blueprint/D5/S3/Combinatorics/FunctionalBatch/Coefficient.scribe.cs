using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FunctionalBatch;

internal sealed class FunctionalBatchCoefficientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FunctionalBatch/Coefficient.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/essayagzabokritskiy2026functionalbatch");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Direct nonvanishing of the functional batch polynomial in even order",
        H("Nonvanishing of the Degree N + 1 Coefficient"), Blocks(
            Describe.Lean(DescribeId.Create("direct-coefficient-nonvanishing"),
                DeclarationHandle.Create(Prefix + "directCoefficient_ne_zero_of_card_eq_projectiveCount"),
                H("All demand coefficients are nonzero"), StatementSource.FromAuthor(Disp(Nonvanishing())),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let N be the geometric sum of length s and ratio q = 2^ℓ, with ℓ at least two and s positive. The variables are indexed by a finite point type. An independent index type has N elements and specifies N subsets H of points. Let X be the sum of all variables and X_H the sum over H. The integer polynomial is X times the product of X − q X_H over the N subset indices. For every exponent vector of weight N + 1 its coefficient is nonzero.")),
                    Paragraph(Text("The unshifted falling-factorial valuation bound is the binary characteristic instance of Essayag and Zabokritskiy, Lemma 3.5. The additional factor N + 1 has valuation exactly one because q is divisible by four. This gives a strict bound by ℓj for the valuation of (N + 1) falling j, for every positive j up to N.")),
                    Paragraph(Text("Divide the degree N + 1 coefficient by its positive multinomial. Selecting no correction contributes one. A selection of j positive corrections has a factor (-q)^j, divided by (N + 1) falling j, times an integer product of falling factorials. The strict valuation bound lets an odd common denominator clear all corrections and leaves an odd numerator. Terms whose selected exponents exceed the demand contribute zero."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula N(int value) => new Formula.Number(value);
    private static Formula App(string name, params Formula[] args) => Call(name, args);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Not(Eq(a, b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Add(Formula a, Formula b) => Seq(a, Plus, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Nat => X("Nat");
    private static Formula Finsupp(Formula index) => App("Finsupp", index, Nat);

    private static Formula Nonvanishing()
    {
        var p = X("P");
        var i = X("I");
        var h = X("H");
        var c = X("c");
        var ell = X("ell");
        var s = X("s");
        var q = Pow(N(2), ell);
        var size = App("card", i);
        var nonzero = Ne(App("coeff", App("directCoefficientPolynomial", h, q), c), N(0));
        var demands = All("c", Finsupp(p), Imp(Eq(App("weight", c), Add(size, N(1))), nonzero));
        var parameters = All("ell", Nat, All("s", Nat,
            Imp(Le(N(2), ell), Imp(Le(N(1), s), Imp(Eq(size, App("projectiveCount", q, s)), demands)))));
        return All("P", X("FiniteType"), All("I", X("FiniteType"), All("H", Arrow(i, App("Finset", p)), parameters)));
    }

}
