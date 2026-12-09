using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonTripleSumsetTrajectoriesDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories";
    private const string ProblemSlug = "nathanson-2025-problem-12-triple-sumset-trajectories";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/nathanson2025sumsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exactly ℓ distinct prefixes of ordinary sumset cardinalities occur for three-element integer sets when ℓ ≥ 4.",
        H("Nathanson Problem 12 on three-element sumset trajectories"),
        Blocks(Describe.Lean(
            DescribeId.Create("nathanson-triple-sumset-trajectories"),
            DeclarationHandle.Create(Result),
            H("Classification of the finite prefixes"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Problem 12 of arXiv:2411.02365v5, §7, p. 17 asks for R♯ℤ(ℓ, 3) for ℓ ≥ 4.")),
                Paragraph(Text("The coordinate i counts the ordinary (i.val + 1)-fold sumset, allowing repeated summands from the same A at all orders. Subtractions in the profile take place in ℕ. The first conjunct gives exactly ℓ distinct profiles. The equivalence requires every listed profile to be realized and every length-ℓ trajectory of a three-element integer set to occur in the list.")),
                Paragraph(Text("Nathanson's Theorem 9 states the fixed-order spectrum. Its proof counts canonical coefficient pairs for a normalized triple {0, a, b}, with the same b at every order. Shin's Corollary 2.7 also states a fixed-order spectrum. Its proof gives a single Hilbert series for each triple, whose coefficients supply all orders. The prefix classification compares the profiles at order b, the first order where the count falls below the full binomial count. All b ≥ ℓ + 1 share the length-ℓ prefix of full binomial counts, and {0, 1, b} realizes every listed profile."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var length = Ell;
        var b = F.Id("b");
        var i = F.Id("i");
        var a = F.Id("A");
        var t = F.Id("t");
        var profile = F.Id("profile");
        var trajectories = F.Id("trajectories");
        var indexType = Call("Fin", length);
        var tupleType = Arrow(indexType, Naturals());
        var order = Add(Qualified("Fin", "val", i), D(1));
        var upper = Add(order, D(2));
        var profileValue = Lambda("b", Naturals(), Lambda("i", indexType,
            Subtract(Choose(upper), Choose(Subtract(upper, b)))));
        var image = Qualified("Finset", "image", profile,
            Qualified("Finset", "Icc", D(2), Add(length, D(1))));
        var witness = Bind(FormulaQuantifier.Exists, "A", Call("Finset", Integers()),
            Logic(Equal(Card(a), D(3)), FormulaLogicOperator.And,
                Bind(FormulaQuantifier.ForAll, "i", indexType,
                    Equal(new Formula.Apply(t, [i]), Card(Call("nsmul", order, a))))));
        var classification = Bind(FormulaQuantifier.ForAll, "t", tupleType,
            Logic(new Formula.Relation(t, FormulaRelationOperator.MemberOf, trajectories),
                FormulaLogicOperator.Iff, witness));
        var body = Let(profile, Arrow(Naturals(), tupleType), profileValue,
            Let(trajectories, Call("Finset", Parenthesized(tupleType)), image,
                Logic(Equal(Card(trajectories), length), FormulaLogicOperator.And, classification)));
        var lowerBound = new Formula.Relation(D(4), FormulaRelationOperator.LessThanOrEqual, length);
        var hypothesis = new Formula.Subscript(F.Id("h"), length);
        return Seq(Forall, Sp, Parenthesized(Typed(length, Naturals())), Sp,
            Parenthesized(Typed(hypothesis, lowerBound)), Comma, Sp, body);
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Named(owner), Dot, Named(name)), [.. args]);
    private static Formula Choose(Formula upper) => Qualified("Nat", "choose", upper, D(2));
    private static Formula Card(Formula set) => Qualified("Finset", "card", set);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Typed(Formula name, Formula type) => Seq(name, Sp, Colon, Sp, type);
    private static Formula Arrow(Formula domain, Formula codomain) => new Formula.TypeArrow(domain, codomain);
    private static Formula Let(Formula name, Formula type, Formula value, Formula body) =>
        Seq(Named("let"), Sp, Typed(name, type), Sp, Colon, Eq, Sp, value, Semi, Sp, body);
    private static Formula Lambda(string name, Formula type, Formula body) =>
        Seq(LambdaLower, Sp, Parenthesized(Typed(F.Id(name), type)), Sp, Mapsto, Sp, body);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Parenthesized(left), op, Parenthesized(right));
}
