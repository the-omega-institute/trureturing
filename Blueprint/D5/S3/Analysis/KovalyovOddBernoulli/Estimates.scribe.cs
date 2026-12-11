using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.KovalyovOddBernoulli;

internal sealed class KovalyovOddBernoulliEstimatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analysis/KovalyovOddBernoulli/Estimates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/kovalyov2026exponentialfield");

    private static readonly Formula Field = F.Id("F");
    private static readonly Formula Exponential = F.Id("e");
    private static readonly Formula Degree = F.Id("n");
    private static readonly Formula Index = F.Id("k");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula Y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponential-field data and the two truncated sums.",
        H("Exponential-field data and truncated sums"),
        Blocks(
            Node("FieldExponential", "Exponential field data", FieldLaws(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "For a field F with a linear order, the structure holds a function from F to F " +
                "and the four axioms EF0 through EF3 of Definition 2.16. The ordered-ring " +
                "compatibility of the order is supplied separately in the theorem."),
            Node("FieldExponential.log", "Logarithm on positive elements", LogLaw(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "The logarithm chooses a preimage using surjectivity onto the positive elements. " +
                "Strict increase gives uniqueness. In the formulas the proof argument for positivity is suppressed. " +
                "This is the inverse used in Definitions 2.16 and 2.18."),
            Node("falling", "Field binomial coefficient", FallingLaw(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "The k-th falling Pochhammer polynomial evaluated at y is the product of " +
                "y minus the field images of the indices from zero through k minus one. " +
                "The empty product is one and the factorial is cast to F. Lean field division uses a/0 = 0. " +
                "The factorials are nonzero in the ordered-field application."),
            Node("truncExp", "Truncated exponential sum", ExponentialSum(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "Both endpoints of the sum are included. The formula uses Lean field division, with a/0 = 0. " +
                "In the ordered-field application the factorials are nonzero and this is E_n from Definition 2.17."),
            Node("truncBinom", "Truncated binomial sum", BinomialSum(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "Both endpoints of the sum are included. Its coefficients use the same Lean field division as falling. " +
                "In the ordered-field application this is the binomial sum in Question 5.4."))));

    private static DocumentBlock Node(string name, string title, Formula formula,
        DescribeRole role, AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("kovalyov-odd-bernoulli-" + name.Replace(".", "-").Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name.Split('.')[^1]), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role);

    private static Formula FieldLaws()
    {
        var z = F.Id("z");
        var w = F.Id("w");
        var b = F.Id("b");
        var positive = All("z", Field, Less(D(0), ExpAt(z)));
        var additive = All("z", Field, All("w", Field,
            Equal(ExpAt(Add(z, w)), Multiply(ExpAt(z), ExpAt(w)))));
        var increasing = All("z", Field, All("w", Field,
            ImpliesTo(Less(z, w), Less(ExpAt(z), ExpAt(w)))));
        var ontoPositive = All("b", Field, ImpliesTo(Less(D(0), b),
            Quantify(FormulaQuantifier.Exists, "z", Field, Equal(ExpAt(z), b))));
        return ForExponential(And(Parenthesized(positive),
            And(Parenthesized(additive), And(Parenthesized(increasing), Parenthesized(ontoPositive)))));
    }

    private static Formula LogLaw()
    {
        var b = F.Id("b");
        return ForExponential(All("b", Field, ImpliesTo(Less(D(0), b),
            Equal(ExpAt(LogAt(b)), b))));
    }

    private static Formula FallingLaw()
    {
        var i = F.Id("i");
        return ForField(All("k", Naturals(), All("y", Field,
            Equal(Call("falling", Y, Index),
                new Formula.Fraction(FiniteOperator(Prod, "i", Index,
                    Parenthesized(Subtract(Y, Cast(i)))), Cast(Factorial(Index)))))));
    }

    private static Formula ExponentialSum()
    {
        var u = F.Id("u");
        return ForField(All("n", Naturals(), All("u", Field,
            Equal(Call("truncExp", Degree, u), FiniteOperator(Sum, "k", Add(Degree, D(1)),
                new Formula.Fraction(Pow(u, Index), Cast(Factorial(Index))))))));
    }

    private static Formula BinomialSum() =>
        ForField(All("n", Naturals(), All("y", Field, All("x", Field,
            Equal(Call("truncBinom", Degree, Y, X), FiniteOperator(Sum, "k", Add(Degree, D(1)),
                Multiply(Call("falling", Y, Index), Pow(X, Index))))))));

    private static Formula ForField(Formula body) =>
        All("F", Word("Type"), Seq(Instance("Field"), body));

    private static Formula ForExponential(Formula body) =>
        ForField(Seq(Instance("LinearOrder"), All("e", Call("FieldExponential", Field), body)));

    private static Formula Instance(string name) => Seq(OpenBracket, Call(name, Field), CloseBracket, Sp);

    private static Formula ExpAt(Formula argument) => Apply(Seq(Exponential, Dot, Word("exp")), argument);
    private static Formula LogAt(Formula argument) => Apply(Seq(Exponential, Dot, Word("log")), argument);
    private static Formula Call(string name, params Formula[] args) => Apply(Word(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Word(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Field));
    private static Formula Factorial(Formula value) => Seq(value, Bang);
    private static Formula Pow(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));
    private static Formula FiniteOperator(Formula op, string index, Formula limit, Formula body) =>
        Seq(op, Underscore, Grp(F.Id(index), InMacro, Sp, Call("range", limit)), Sp, body);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula All(string name, Formula type, Formula body) =>
        Quantify(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Quantify(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula ImpliesTo(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
