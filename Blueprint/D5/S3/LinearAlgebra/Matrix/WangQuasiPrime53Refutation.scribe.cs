using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class WangQuasiPrime53RefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/wang2024primematrix");

    private static readonly Formula A = F.Id("A"), B = F.Id("B"), C = F.Id("C"), K = F.Id("K");
    private static readonly Formula X = F.Id("X"), Y = F.Id("Y"), M = F.Id("m"), N = F.Id("n"), J = F.Id("k");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Complex = Seq(Mathbb, Grp(F.Id("C")));

    private static readonly Formula Field = Call("Field", K);
    private static readonly Formula FieldWithStar = And(Field, Call("Star", K));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank-one matrix refutes Wang's orthogonal quasi-prime decomposition over the reals and complexes.",
        H("Wang's orthogonal quasi-prime decomposition"),
        Blocks(
            Entry("padded-identity", "paddedIdentity", "Rectangular identities",
                ForScalars(And(Call("Zero", K), Call("One", K)), ForDimensions(
                    Equal(Call("paddedIdentity", K, M, N), Call("rectangularKroneckerDelta", K, M, N)))),
                "The m by n matrix has entry one at equal row and column indices and zero elsewhere. "
                + "For m ≤ n it is the horizontal block [I_m | 0]. For n ≤ m it is the vertical block [I_n; 0]."),
            Entry("left-inverse", "HasLeftInverse", "Left inverse",
                ForRectangularMatrices(LeftInverse()),
                "For A of size m by n require m ≤ n and an m by m matrix B with BA = [I_m | 0]."),
            Entry("right-inverse", "HasRightInverse", "Right inverse",
                ForRectangularMatrices(RightInverse()),
                "For A of size m by n require n ≤ m and an n by n matrix C with AC = [I_n; 0]."),
            Entry("quasi-invertible", "QuasiInvertible", "Quasi-invertibility",
                ForRectangularMatrices(QuasiInvertible()),
                "Exactly one of the two inverse conditions holds."),
            Entry("semi-prime", "SemiPrime", "Semi-primality",
                ForDimensions(Logic(Call("SemiPrime", M, N), FormulaLogicOperator.Iff,
                    Call("Prime", Call("min", M, N)))),
                "The smaller of the row and column counts is prime."),
            Entry("quasi-prime", "QuasiPrime", "Quasi-primality",
                ForRectangularMatrices(QuasiPrime()),
                "An m by n matrix A is a product XY through some inner dimension k. "
                + "The m by k matrix X and the k by n matrix Y are each semi-prime and quasi-invertible."),
            Entry("orthogonal", "Orthogonal", "Orthogonality",
                ForScalars(FieldWithStar, Bind(FormulaQuantifier.ForAll, "n", Naturals,
                    ForSquarePair(N, Logic(Call("Orthogonal", A, B), FormulaLogicOperator.Iff, Orthogonality(A, B))))),
                "For square A and B the two requirements are AB* = 0 and A*B = 0. "
                + "The star denotes transpose over the reals and conjugate transpose over the complexes."),
            Entry("conjecture", "Conjecture53", "Conjecture 5.3 over a scalar field",
                ForScalars(FieldWithStar, Logic(Call("Conjecture53", K), FormulaLogicOperator.Iff, Conjecture())),
                "For every even n > 2 and every n by n matrix A, some quasi-prime matrices X and Y "
                + "are orthogonal and A = X + Y."),
            Entry("witness", "witness", "Order-four rank-one witness",
                ForScalars(Field, Equal(Call("witness", K), Call("diag", D(1), D(0), D(0), D(0)))),
                "The only nonzero entry is the leading diagonal entry, which is one.",
                provenance: AssessedProvenance.FromRepo(Source)),
            Entry("rank-obstruction", "rank_le_one_of_witness_sum", "Rank bound for a summand",
                RankObstruction(),
                "Here K is a field with a star ring structure and a compatible partial order making it a star ordered ring. "
                + "If A + B is this witness, every column of B after the first is the negative of the "
                + "corresponding column of A. When A*B vanishes, its diagonal entries give zero Hermitian "
                + "squared norm for each such column of A. Then A is an outer product supported in the first column.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Entry("claim", "claim", "The real and complex readings",
                Logic(Call("claim"), FormulaLogicOperator.Iff, Claim()),
                "The disjunction states that Conjecture 5.3 holds over at least one of the two fields.",
                provenance: AssessedProvenance.FromRepo(Source)),
            Entry("result", "result", "Counterexample over both fields",
                Not(Claim()),
                "For a quasi-prime matrix of order four, semi-primality forces the inner dimension k to "
                + "be prime and below four. The leading identity blocks force both factor ranks to be k. "
                + "The product rank inequality then gives rank k. If two orthogonal quasi-prime summands "
                + "gave the order-four witness, the rank bound would force the first summand to have rank "
                + "at most one, contradicting its prime rank. Thus the conjecture fails over each field.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("haoming-wang-2024-quasi-prime-conjecture-5-3"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(string id, string declaration, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Definition, AssessedProvenance? provenance = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), provenance ?? AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula LeftInverse() => Logic(Call("HasLeftInverse", A), FormulaLogicOperator.Iff,
        And(LeqRel(M, N), Bind(FormulaQuantifier.Exists, "B", Mat(M, M),
            Equal(Multiply(B, A), Call("paddedIdentity", K, M, N)))));

    private static Formula RightInverse() => Logic(Call("HasRightInverse", A), FormulaLogicOperator.Iff,
        And(LeqRel(N, M), Bind(FormulaQuantifier.Exists, "C", Mat(N, N),
            Equal(Multiply(A, C), Call("paddedIdentity", K, M, N)))));

    private static Formula QuasiInvertible()
    {
        Formula left = Call("HasLeftInverse", A);
        Formula right = Call("HasRightInverse", A);
        return Logic(Call("QuasiInvertible", A), FormulaLogicOperator.Iff,
            Or(And(left, Not(right)), And(right, Not(left))));
    }

    private static Formula QuasiPrime() => Logic(Call("QuasiPrime", A), FormulaLogicOperator.Iff,
        Bind(FormulaQuantifier.Exists, "k", Naturals,
            Bind(FormulaQuantifier.Exists, "X", Mat(M, J),
                Bind(FormulaQuantifier.Exists, "Y", Mat(J, N),
                    And(Call("SemiPrime", M, J), And(Call("QuasiInvertible", X),
                        And(Call("SemiPrime", J, N), And(Call("QuasiInvertible", Y),
                            Equal(A, Multiply(X, Y))))))))));

    private static Formula Orthogonality(Formula left, Formula right) =>
        And(Equal(Multiply(left, Call("adjoint", right)), D(0)),
            Equal(Multiply(Call("adjoint", left), right), D(0)));

    private static Formula Conjecture() =>
        Bind(FormulaQuantifier.ForAll, "n", Naturals,
            Imp(And(Call("Even", N), new Formula.Relation(D(2), FormulaRelationOperator.LessThan, N)),
                Bind(FormulaQuantifier.ForAll, "A", Mat(N, N),
                    Bind(FormulaQuantifier.Exists, "X", Mat(N, N),
                        Bind(FormulaQuantifier.Exists, "Y", Mat(N, N),
                            And(Call("QuasiPrime", X), And(Call("QuasiPrime", Y),
                                And(Orthogonality(X, Y), Equal(A, Add(X, Y))))))))));

    private static Formula RankObstruction()
    {
        Formula structure = And(And(Field, Call("StarRing", K)),
            And(Call("PartialOrder", K), Call("StarOrderedRing", K)));
        return ForScalars(structure, ForSquarePair(D(4),
            Imp(Equal(Multiply(Call("adjoint", A), B), D(0)),
                Imp(Equal(Call("witness", K), Add(A, B)), LeqRel(Call("rank", A), D(1))))));
    }

    private static Formula ForScalars(Formula structure, Formula body) =>
        Bind(FormulaQuantifier.ForAll, "K", Call("Type"), Imp(structure, body));

    private static Formula ForDimensions(Formula body) =>
        Bind(FormulaQuantifier.ForAll, "m", Naturals, Bind(FormulaQuantifier.ForAll, "n", Naturals, body));

    private static Formula ForRectangularMatrices(Formula body) =>
        ForScalars(Field, ForDimensions(Bind(FormulaQuantifier.ForAll, "A", Mat(M, N), body)));

    private static Formula ForSquarePair(Formula size, Formula body) =>
        Bind(FormulaQuantifier.ForAll, "A", Mat(size, size),
            Bind(FormulaQuantifier.ForAll, "B", Mat(size, size), body));

    private static Formula Claim() => Or(Call("Conjecture53", Real), Call("Conjecture53", Complex));
    private static Formula Mat(Formula m, Formula n) => Call("Mat", K, m, n);

    private static Formula Call(string name, params Formula[] args) => args.Length == 0
        ? Seq(Operatorname, Grp(F.Id(name)))
        : new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), type, body);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);
    private static Formula Or(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Imp(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Not(Formula body) => Seq(Neg, Sp, Open, body, Close);
    private static Formula LeqRel(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
