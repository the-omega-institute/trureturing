using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class KohenConstantTermCutoffRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.";
    private static readonly LibraryNoteRef Kohen = LibraryNoteRef.Create("D5/L/Algebra/kohen2026linear");
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula LaurentIntegers => Call("LaurentPolynomial", Integers);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer Laurent polynomial of degree three refutes Kohen's constant-term cutoff.",
        H("Kohen's constant-term cutoff conjecture"),
        Blocks(
            Node("degree", "Largest absolute exponent", DegreeFormula(),
                AssessedProvenance.FromLiterature(Kohen),
                "Section 1.1, p. 3, says that “deg Q denotes the largest absolute value of "
                + "any exponent on any single variable in Q”. In one variable, degree takes the "
                + "finite supremum of the natural absolute values of the integer exponents with "
                + "nonzero coefficient. The empty support has supremum zero."),
            Node("constantTerm", "Integer constant terms", ConstantTermFormula(),
                AssessedProvenance.FromLiterature(Kohen),
                "Section 1.1, p. 3, calls ct[Q] “the constant term of Q”. For Q=Pⁿ, "
                + "this is the integer coefficient at exponent zero of the Laurent power. "
                + "The natural index n may be zero."),
            Node("claim", "The full univariate conjecture", ClaimFormula(),
                AssessedProvenance.FromLiterature(Kohen),
                "ArXiv v1 gives the same statement as Conjecture 1 with Proposition 6. "
                + "The implication quantifies over every one-variable integer "
                + "Laurent polynomial and every natural prime. Both indices are natural, the "
                + "cutoff is strict, and divisibility uses the integer image of the prime.",
                quote: ConjectureQuote()),
            Node("result", "The conjectured cutoff fails", new Formula.Not(F.Id("claim")),
                AssessedProvenance.FromRepo(Kohen),
                "Take P=X⁻²+1+X³ and p=2. The support has exponents −2, 0 and 3, so the "
                + "degree is three and the strict cutoff is eight. Write S=1+X²+X⁵. "
                + "Since P=X⁻²S, the coefficient of exponent zero in Pⁿ is the coefficient "
                + "of exponent 2n in Sⁿ. Multiplication by S gives each row of integer "
                + "coefficients by adding the preceding row at offsets zero, two and five, "
                + "with negative indices contributing zero. The constant terms at indices "
                + "zero through seven are 1, 1, 1, 1, 1, 11, 61 and 211, all odd. At index "
                + "fifteen the constant term is 665666=2·332833. This gives the premise and "
                + "contradicts the required existence of an index below eight.",
                DescribeRole.Theorem,
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kohen-2026-constant-term-cutoff-conjecture-13"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string selector, string title, Formula statement,
        AssessedProvenance provenance, string prose, DescribeRole role = DescribeRole.Definition,
        DocumentBlock? quote = null, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("kohen-constant-term-" + selector.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + selector), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            quote is null ? Blocks(Paragraph(Text(prose))) : Blocks(quote, Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static DocumentBlock ConjectureQuote()
    {
        var polynomial = F.Id("P");
        var prime = F.Id("p");
        return Paragraph(
            Text("Conjecture 13, p. 9, states “Proposition 12 holds for "),
            Math(Eq(Seq(F.Id("B"), Underscore, Grp(polynomial, Comma, prime)),
                new Formula.Power(prime, Call("deg", polynomial)))),
            Text(" when "), Math(polynomial), Text(" has one variable ("),
            Math(Eq(F.Id("r"), F.D(1))), Text(").”"));
    }

    private static Formula DegreeFormula()
    {
        var p = F.Id("P");
        return All("P", LaurentIntegers,
            Eq(Call("degree", p), Call("sup", Call("support", Call("coeff", p)), Seq(F.Id("Int"), Dot, F.Id("natAbs")))));
    }

    private static Formula ConstantTermFormula()
    {
        var p = F.Id("P");
        var n = F.Id("n");
        return All("P", LaurentIntegers, All("n", Naturals,
            Eq(Call("constantTerm", p, n), Call("coeff", new Formula.Power(p, n), F.D(0)))));
    }

    private static Formula ClaimFormula()
    {
        var polynomial = F.Id("P");
        var prime = F.Id("p");
        var n = F.Id("n");
        var early = F.Id("m");
        var castPrime = Seq(Open, prime, Sp, Colon, Sp, Integers, Close);
        Formula DividesAt(Formula index) =>
            new Formula.Relation(castPrime, FormulaRelationOperator.Divides,
                Call("constantTerm", polynomial, index));
        var bound = new Formula.Power(prime, Call("degree", polynomial));
        var earlyZero = Exists("m", Naturals,
            new Formula.Logic(new Formula.Relation(early, FormulaRelationOperator.LessThan, bound),
                FormulaLogicOperator.And, DividesAt(early)));
        var assertion = All("P", LaurentIntegers, All("p", Naturals,
            Imp(Call("Nat.Prime", prime), Imp(Exists("n", Naturals, DividesAt(n)), earlyZero))));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, assertion);
    }

    private static Formula Call(string name, params Formula[] args)
    {
        var parts = name.Split('.');
        Formula head = F.Id(parts[0]);
        for (var i = 1; i < parts.Length; i++)
            head = Seq(head, Dot, F.Id(parts[i]));
        return new Formula.Apply(head, [.. args]);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
