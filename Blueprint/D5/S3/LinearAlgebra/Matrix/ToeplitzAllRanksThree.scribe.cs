using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class ToeplitzAllRanksThreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/garciamarco2025toeplitzfactors");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordinary Toeplitz factor count in dimension three is three for all, invertible, and singular complex matrices.",
        H("The sharp Toeplitz number in dimension three"),
        Blocks(
            Node("decomposition", "HasToeplitzDecomposition", "Positive ordered Toeplitz decompositions",
                DescribeRole.Definition, Decomposition(), AssessedProvenance.FromLiterature(Source),
                "A decomposition of length k uses k same-size ordinary Toeplitz matrices, multiplied in index order. "
                + "The length must be positive for every input, including zero and the identity."),
            Node("invertible-three", "invertible_three", "Three invertible factors",
                DescribeRole.Theorem, All(Logic(Unit(A), FormulaLogicOperator.Implies, Ordered(A, Num(3), true))),
                AssessedProvenance.FromRepo(),
                "An invertible complex matrix of size three has rank three. The ordered rank-three "
                + "factorization supplies three ordinary Toeplitz factors that are all invertible."),
            Node("all-three", "all_three", "Three factors in every rank",
                DescribeRole.Theorem, All(Has(A, Num(3))), AssessedProvenance.FromRepo(Source),
                "The rank is at most three. Rank zero uses zero followed by two identities. "
                + "For rank one, write the matrix as an outer product. Two lower triangular Toeplitz matrices "
                + "on either side of the upper-right matrix unit give that product, as in Proposition 4.1. "
                + "ToeplitzRankTwo supplies the rank-two factors, and ToeplitzInvertibleThree supplies "
                + "the ordered product in rank three."),
            Node("toeplitz-number", "toeplitzNumber", "Least positive factor count",
                DescribeRole.Definition, All(Equal(Count(A),
                    F.Seq(F.Min, Set(K, Naturals, Has(A, K))))), AssessedProvenance.FromLiterature(Source),
                "The length-three decomposition makes the set of admissible positive lengths nonempty. "
                + "The Toeplitz number takes its least element."),
            Node("toeplitz-number-spec", "toeplitzNumber_spec", "Attainment and minimality",
                DescribeRole.Theorem, Minimum(), AssessedProvenance.FromRepo(),
                "There is a decomposition at the selected length, and every positive decomposition length "
                + "is at least that large."),
            Node("invertible-witness", "invertible_witness", "Invertible witness of length three",
                DescribeRole.Theorem, Witness(false), AssessedProvenance.FromRepo(Source),
                "The diagonal matrix with entries 1, 2, 3 is invertible. The nine entry equations for a "
                + "two-factor product yielding a diagonal matrix with entries d, e, f force "
                + "e(d − e)(f − d)(f − e) to vanish by the polynomial certificate in Theorem 3.2. "
                + "This expression is −4 for the witness. An ordinary Toeplitz identity would extend any "
                + "length-one decomposition to length two, so the least positive length is three."),
            Node("rank-two-witness", "rank_two_witness", "Singular witness of length three",
                DescribeRole.Theorem, Witness(true), AssessedProvenance.FromRepo(Source),
                "The diagonal matrix with entries 0, 1, 2 has rank two and is singular. The same polynomial "
                + "obstruction evaluates to −2. Identity padding again excludes length one."),
            Node("sharp-factor-count", "sharp_factor_count", "Three attained maxima",
                DescribeRole.Theorem, Maxima(), AssessedProvenance.FromRepo(Source),
                "The uniform upper bound is attained by the invertible and singular witnesses. "
                + "The largest least positive length is three over all complex matrices of size three, "
                + "over the invertible inputs, and over the singular inputs. The maximum over all inputs "
                + "settles the dimension-three specialization of Conjecture 5.3 of García-Marco, "
                + "Márquez-Corbella and Seco. Higher dimensions are outside the theorem's scope.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("garcia-marco-2025-toeplitz-three"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role,
        Formula statement, AssessedProvenance provenance, string proof, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), provenance, Blocks(Paragraph(Text(proof))), role,
            openProblemResolutionClaim: resolution);

    private static Formula A => Id("A");
    private static Formula K => Id("k");
    private static Formula Naturals => F.Seq(F.Mathbb, F.Grp(Id("N")));
    private static Formula Has(Formula a, Formula k) => Apply("HasToeplitzDecomposition", a, k);
    private static Formula Count(Formula a) => Apply("toeplitzNumber", a);
    private static Formula Unit(Formula a) => Apply("IsUnit", a);
    private static Formula Not(Formula proposition) => F.Seq(F.Neg, Group(proposition));
    private static Formula All(Formula body) => Bind(F.Forall, A, Mat, body);

    private static Formula Decomposition() =>
        All(Bind(F.Forall, K, Naturals, Logic(Has(A, K), FormulaLogicOperator.Iff,
            And(new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, K), Ordered(A, K, false)))));

    private static Formula Minimum() => All(And(Has(A, Count(A)),
        Bind(F.Forall, K, Naturals, Logic(Has(A, K), FormulaLogicOperator.Implies,
            new Formula.Relation(Count(A), FormulaRelationOperator.LessThanOrEqual, K)))));

    private static Formula Witness(bool singular)
    {
        var matrix = singular ? Apply("diag", Num(0), Num(1), Num(2)) : Apply("diag", Num(1), Num(2), Num(3));
        var count = Equal(Count(matrix), Num(3));
        return singular ? And(Equal(Apply("rank", matrix), Num(2)), And(Not(Unit(matrix)), count))
            : And(Unit(matrix), count);
    }

    private static Formula Maxima()
    {
        var count = F.Seq(F.Operatorname, F.Grp(Id("toeplitzNumber")));
        var all = Apply("range", count);
        var units = Apply("image", count, Set(A, Mat, Unit(A)));
        var singular = Apply("image", count, Set(A, Mat, Not(Unit(A))));
        return And(Apply("IsGreatest", all, Num(3)),
            And(Apply("IsGreatest", units, Num(3)), Apply("IsGreatest", singular, Num(3))));
    }

    private static Formula Set(Formula value, Formula type, Formula predicate) =>
        F.Seq(F.OpenBrace, value, F.Colon, F.Sp, type, F.Sp, F.Mid, F.Sp, predicate, F.CloseBrace);

    private static Formula Ordered(Formula a, Formula k, bool invertible)
    {
        var f = Id("F");
        var i = Id("i");
        var indices = Apply("Fin", k);
        Formula fi = new Formula.Apply(f, [i]);
        var toeplitz = Bind(F.Forall, i, indices, Apply("IsOrdinaryToeplitz", fi));
        var product = Equal(a, Apply("prod", Apply("ofFn", f)));
        var conditions = invertible ? And(toeplitz, And(Bind(F.Forall, i, indices, Apply("IsUnit", fi)), product))
            : And(toeplitz, product);
        return Bind(F.Exists, f, F.Seq(indices, F.Sp, F.To, F.Sp, Mat), conditions);
    }

    private static Formula Mat => new Formula.Power(F.Seq(F.Mathbb, F.Grp(Id("C"))),
        F.Seq(Num(3), F.Times, Num(3)));

    private static Formula Bind(Formula quantifier, Formula variables, Formula type, Formula body) =>
        F.Seq(quantifier, F.Sp, Group(F.Seq(variables, F.Colon, F.Sp, type)), F.Comma, F.Sp, Group(body));

    private static Formula Group(Formula body) => F.Seq(F.Open, body, F.Close);

    private static Formula Logic(Formula left, FormulaLogicOperator operation, Formula right) =>
        new Formula.Logic(Group(left), operation, Group(right));

    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(Id(name))), [.. arguments]);
}
