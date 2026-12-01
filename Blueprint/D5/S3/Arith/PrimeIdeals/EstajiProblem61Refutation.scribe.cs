using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimeIdeals;

internal sealed class EstajiProblem61RefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/estaji2026nabsorbingideals");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One prime ideal on the real line refutes the representation in Estaji Problem 6.1 at every positive order.",
        H("A prime ideal outside every finite principal-intersection representation"),
        Blocks(
            Node("zeroSet", "Zero set of a continuous real function", ZeroSetStatement(),
                "The function belongs to C(X), the ring of continuous real-valued functions "
                + "on a topological space X. Its zero set consists of the points mapped to zero.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("IsZIdeal", "Closure under enlarging zero sets", ZIdealStatement(),
                "For any ideal Q of C(X), membership of g extends to any f whose zero set "
                + "contains the zero set of g. This predicate alone permits the whole ring.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("IsNAbsorbing", "Absorption of a product after deleting one factor",
                AbsorbingStatement(),
                "I is an ideal of a commutative ring R. Proper means I differs from the top ideal. "
                + "Fin(m) indexes m positions. omit(a,j) is the product of the n entries "
                + "of a other than entry j. The expression prod(a) multiplies all n+1 entries.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "Existence of a positive order satisfying Problem 6.1", ClaimStatement(),
                "Ty denotes Tychonoff spaces, taken to be Hausdorff and completely regular. "
                + "The claim asks whether there exists a positive order n for which the source "
                + "representation holds for every such X and ideal I. Each Abs predicate uses "
                + "that same order n. J(X) denotes the ideals of C(X). Span denotes a principal "
                + "ideal when applied to a singleton. The inner Inf binds i over Fin(k) and is "
                + "the whole ring for k=0. This is the forward direction from a non-z, "
                + "n-absorbing I.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Describe.Lean(
                DescribeId.Create("estaji-problem-sixty-one-result"),
                DeclarationHandle.Create(Owner + ".result"),
                H("The representation fails"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On the usual real line let u(x)=|x| and let b(x)=exp(-1/|x|) off zero, "
                    + "with b(0)=0. Both vanish just at zero. A multiplier expressing a power "
                    + "u^m as a multiple of b would equal x^m exp(1/x) for x>0, contradicting "
                    + "continuity at zero. A prime ideal P containing b and avoiding the powers "
                    + "of u exists by prime ideal separation. Its omission of u makes it non-z. "
                    + "For every positive n, primeness supplies a factor in P and a different "
                    + "factor can be omitted. If f generated P, then f would vanish just at zero. "
                    + "Primeness puts sqrt(|f|) in P because its fourth power is f squared. "
                    + "Writing sqrt(|f|)=mf would force m squared times |f| to be one off zero, "
                    + "contradicting continuity at zero. Thus if P lay in each proposed "
                    + "principal ideal, none of its generators could belong to P. Any z-ideal Q "
                    + "containing P contains u. Consequently u times the product of the generators "
                    + "is in the proposed intersection and outside P. The empty product is one. "
                    + "This same P excludes representations for all positive n, even without "
                    + "an absorption condition on Q."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("estaji-problem-6-1"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
        DescribeId.Create("estaji-problem-sixty-one-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Owner + "." + name), H(title),
        StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), role);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula X => F.Id("X");
    private static Formula I => F.Id("I");
    private static Formula Q => F.Id("Q");
    private static Formula N => F.Id("n");
    private static Formula K => F.Id("k");
    private static Formula Functions => Call("C", X);
    private static Formula Ideals => Call("J", X);

    private static Formula All(string v, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), domain, body);
    private static Formula Some(string v, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(v), domain, body);

    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Mem(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula Map(Formula domain, Formula range) => Seq(domain, Sp, To, Sp, range);
    private static Formula At(Formula f, Formula x) => Seq(f, Open, x, Close);
    private static Formula Absorbing(Formula ideal) => Call("Abs", ideal, N);
    private static Formula ZIdeal(Formula ideal) => Call("IsZIdeal", ideal);

    private static Formula ZeroSetStatement()
    {
        var f = F.Id("f");
        var x = F.Id("x");
        return Equal(Call("Z", f), Seq(OpenBrace, Mem(x, X), Sp, Mid, Sp,
            Equal(At(f, x), D(0)), CloseBrace));
    }

    private static Formula ZIdealStatement()
    {
        var g = F.Id("g");
        var f = F.Id("f");
        return IffOf(ZIdeal(Q), Parens(All("g", Functions, All("f", Functions,
            Imp(Mem(g, Q), Imp(new Formula.Relation(Call("Z", g),
                FormulaRelationOperator.SubsetOf, Call("Z", f)), Mem(f, Q)))))));
    }

    private static Formula AbsorbingStatement()
    {
        var a = F.Id("a");
        var j = F.Id("j");
        var positions = Call("Fin", Add(N, D(1)));
        return IffOf(Absorbing(I), Parens(And(Call("Proper", I),
            Parens(All("a", Map(positions, F.Id("R")),
                Imp(Mem(Call("prod", a), I),
                    Some("j", positions, Mem(Call("omit", a, j), I))))))));
    }

    private static Formula ClaimStatement()
    {
        var span = Call("Span", Seq(OpenBrace, At(F.Id("f"), F.Id("i")), CloseBrace));
        var intersection = Call("Inf", Q, Call("Inf", Call("Fin", K), Seq(LambdaLower, Sp, F.Id("i"), Dot, Sp, span)));
        var factors = Some("f", Map(Call("Fin", K), Functions), Equal(I, intersection));
        var representation = Some("k", Nat, Some("Q", Ideals,
            And(Absorbing(Q), And(ZIdeal(Q), Parens(factors)))));
        var forward = Imp(Absorbing(I), Imp(new Formula.Not(ZIdeal(I)), representation));
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, N);
        var universal = All("X", F.Id("Ty"), All("I", Ideals, forward));
        return Equal(F.Id("claim"),
            Parens(Some("n", Nat, And(positive, universal))));
    }
}
