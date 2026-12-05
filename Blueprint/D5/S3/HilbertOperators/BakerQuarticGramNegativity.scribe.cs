using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class BakerQuarticGramNegativityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/BakerQuarticGramNegativity";
    private static readonly LibraryNoteRef Baker =
        LibraryNoteRef.Create("D5/L/HilbertOperators/baker2014anisotropic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Baker's quartic kernel has a negative real Gram form when a > 1.",
        H("A negative Gram form above the threshold"),
        Blocks(
            D("denominator", "The quartic polynomial", Denominator(),
                AssessedProvenance.FromLiterature(Baker), DescribeRole.Definition,
                "The denominator in equation (1) at t = 2 is evaluated over a commutative ring "
                + "so the same polynomial can be used on the real and complex axes."),
            D("kernel", "The reciprocal of the denominator", Kernel(false),
                AssessedProvenance.FromLiterature(Baker), DescribeRole.Definition,
                "This reciprocal is the factor that is multiplied by 1/π in equation (1)."),
            D("normalizedKernel", "The normalized quartic kernel", Kernel(true),
                AssessedProvenance.FromLiterature(Baker), DescribeRole.Definition,
                "Division by π gives the kernel of the operator considered in §4.4."),
            D("exists_negative_gram", "A negative real Gram form", NegativeGram(),
                AssessedProvenance.FromRepo(Baker), DescribeRole.Theorem,
                "For every a > 1 there exist a finite index type, real sample points and real coefficients "
                + "with strictly negative Gram form. A pole-free strip contains an imaginary two-point obstruction. "
                + "Cauchy's formula and analytic uniqueness in a quotient by the closed span of real evaluation "
                + "vectors rule out nonnegativity at all real sample points."))));

    private static DocumentBlock.Describe D(string declaration, string title, Formula statement,
        AssessedProvenance provenance, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("baker-quartic-gram-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + "." + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance, Blocks(Paragraph(Text(prose))), role);

    private static Formula V(string name) => F.Id(name);
    private static Formula N(byte value) => F.D(value);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Left, Open, value, Right, Close);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula statement) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, statement);
    private static Formula Triple(Formula type, Formula statement) =>
        Bind(FormulaQuantifier.ForAll, "a", type,
            Bind(FormulaQuantifier.ForAll, "x", type, Bind(FormulaQuantifier.ForAll, "y", type, statement)));

    private static Formula Denominator()
    {
        var r = V("R");
        var a = V("a");
        var x = V("x");
        var y = V("y");
        var two = N(2);
        var polynomial = Call("add", Call("add", N(1), Call("pow", Call("sub", x, y), two)),
            Call("mul", a, Call("pow", Call("add", Call("pow", x, two), Call("pow", y, two)), two)));
        return Bind(FormulaQuantifier.ForAll, "R", V("Type"),
            Seq(OpenBracket, Call("CommRing", r), CloseBracket, Sp,
                Triple(r, Seq(Call("denominator", a, x, y), Sp, Eq, Sp, polynomial))));
    }

    private static Formula Kernel(bool normalized)
    {
        var a = V("a");
        var x = V("x");
        var y = V("y");
        var lhs = Call(normalized ? "normalizedKernel" : "kernel", a, x, y);
        var rhs = normalized
            ? Call("div", Call("kernel", a, x, y), V("pi"))
            : Call("inv", Call("denominator", a, x, y));
        return Triple(V("Real"), Seq(lhs, Sp, Eq, Sp, rhs));
    }

    private static Formula NegativeGram()
    {
        var a = V("a");
        var n = V("n");
        var i = V("i");
        var j = V("j");
        var xi = Call("Apply", V("x"), i);
        var xj = Call("Apply", V("x"), j);
        var ui = Call("Apply", V("u"), i);
        var uj = Call("Apply", V("u"), j);
        var entry = Call("mul", Call("mul", ui, Call("normalizedKernel", a, xi, xj)), uj);
        var sum = Seq(Sum, Underscore, Grp(i), Sp, Sum, Underscore, Grp(j), Sp, entry);
        var nodeType = new Formula.TypeArrow(n, V("Real"));
        var witness = Bind(FormulaQuantifier.Exists, "n", V("Type"),
            Seq(Exists, Sp, OpenBracket, Call("Fintype", n), CloseBracket, Comma, Sp,
                Bind(FormulaQuantifier.Exists, "x", nodeType, Bind(FormulaQuantifier.Exists, "u", nodeType,
                    Seq(sum, Sp, Lt, Sp, N(0))))));
        return Bind(FormulaQuantifier.ForAll, "a", V("Real"),
            Seq(N(1), Sp, Lt, Sp, a, Sp, Implies, Sp, Parenthesized(witness)));
    }
}
