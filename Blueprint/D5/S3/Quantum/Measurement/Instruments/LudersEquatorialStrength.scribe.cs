using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class LudersEquatorialStrengthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/Instruments/LudersEquatorialStrength.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In the binary unbiased Lüders qubit model with a known Z axis, one unknown post-unitary shared by both first outcomes and all inputs within each realization, and the same fixed rank-one orthogonal projector across realizations, the calibrated +X and +Y preparation tables determine the joint law of both outcomes on the equatorial disk.",
        H("Equatorial Lüders strength"),
        Blocks(
            Node("root-effect", "Calibrated first effects", Root(),
                "The sign map takes true to +1 and false to −1. The branch operator is the diagonal positive square root of the corresponding Z effect.", "root_effect"),
            Node("equatorial-branch", "The equatorial branch", Branch(),
                "The Bloch state has trace one. On the disk the branch scales its trace by one half, contracts both transverse coordinates by the same factor and replaces its Z coordinate with the signed strength.", "equatorial_branch"),
            Node("joint-law", "The joint Born law", Joint(),
                "The joint weight is the real part of the Born trace pairing on the unnormalized branch. Pulling the fixed projector back through the common unitary produces a single unit axis for all probes and both branch labels.", "equatorial_joint_law"),
            Node("table-strength", "Realizing prescribed conditional means", TableStrength(),
                "The probe labels false and true denote positive X and positive Y. The table entries are conditional means of the second sign. The branch weights are one half, so they also determine the joint tables. The mean function averages the two branch means and the gap function takes their signed half-difference. Radius is the Euclidean norm of the two branch averages. The squaredStrength function chooses the minus root at false and the plus root at true. With t the squared strength and w the squared longitudinal readout coordinate, their product is the squared gap and (1−t)(1−w) is the squared radius. In the interior, divide the transverse coefficients by the contraction and the gap by the strength. At strength zero choose a longitudinal coordinate of square w. At strength one the transverse coefficients vanish, so choose a transverse vector of squared length 1−w. The resulting Bloch matrix and the fixed projector have the same Hermitian spectrum, giving a common unitary by spectral diagonalization.", "table_strength_iff"),
            Node("admissible-table", "Admissible tables and the uniqueness boundary", Admissible(),
                "The two probe gaps must agree. For radius r and absolute gap s, the remaining condition is r+s ≤ 1. The roots of the squared-strength quadratic lie in the unit interval and its discriminant is [1−(r+s)²][1−(r−s)²]. The strength fiber is the image of the two sign choices under the nonnegative square root. The boundary has one strength, the square root of s. The strict interior has two strengths. When r=s=0 the roots are 0 and 1.", "admissible_table_strengths"),
            Node("equatorial-discrimination", "All equatorial probes share the same law", NoDiscrimination(),
                "The two tables fix the signed transverse coefficients and signed gap. Equal data therefore give equal labeled joint probabilities throughout the calibrated equatorial disk, even for different strengths.", "no_extra_equatorial_discrimination"),
            Node("positive-z", "The positive Z first marginal", PositiveZ(),
                "Summing over the readout outcomes gives the positive first marginal on the positive Z state. This marginal is independent of the common unitary and separates all distinct strengths.", "positive_z_marginal")),
        []));

    private static DocumentBlock Node(string id, string title, Formula formula, string prose, string declaration) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Id(string name) => F.Id(name);
    private static Formula Op(string name) => Seq(Operatorname, Grp(Id(name)));
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Op(name), [.. args]);
    private static Formula Br(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Br(Seq(Id(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(string name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula Some(string name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula AtMost(Formula x, Formula y) => Seq(x, Sp, Leq, Sp, y);
    private static Formula In(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.MemberOf, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(Br(x), FormulaLogicOperator.And, Br(y));
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(Br(x), FormulaLogicOperator.Iff, Br(y));
    private static Formula Implies(Formula x, Formula y) => new Formula.Logic(Br(x), FormulaLogicOperator.Implies, Br(y));
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Sq(Formula x) => Seq(Br(x), Caret, Grp(D(2)));
    private static Formula Sqrt(Formula x) => App("sqrt", x);
    private static Formula Half(Formula x) => Mul(Seq(Frac, Grp(D(1)), Grp(D(2))), Br(x));
    private static Formula Quarter(Formula x) => Mul(Seq(Frac, Grp(D(1)), Grp(D(4))), Br(x));
    private static Formula Adj(Formula x) => Seq(Br(x), Caret, Grp(Star));
    private static Formula State(Formula x, Formula y, Formula z) => App("state", x, y, z);
    private static Formula Matrix => Op("QubitMatrix");
    private static Formula Unitary => Op("QubitUnitary");
    private static Formula Bool => Op("Bool");
    private static Formula Real => Seq(Mathbb, Grp(Id("R")));
    private static Formula TableType => Seq(Bool, Sp, To, Sp, Bool, Sp, To, Sp, Real);
    private static Formula Interval => App("Icc", D(0), D(1));
    private static Formula Eta => Id("e");
    private static Formula Projector => Id("P");
    private static Formula U => Id("U");
    private static Formula B => Id("b");
    private static Formula C => Id("c");
    private static Formula X => Id("x");
    private static Formula Y => Id("y");
    private static Formula M => Id("m");
    private static Formula NegLabel => Op("false");
    private static Formula PosLabel => Op("true");
    private static Formula K => Sqrt(Sub(D(1), Sq(Eta)));
    private static Formula Z => Mul(App("sign", B), Eta);
    private static Formula JointWeight(Formula eta, Formula u, Formula x, Formula y, Formula z, Formula b, Formula c) =>
        App("joint", Projector, eta, u, x, y, z, b, c);
    private static Formula Equator(Formula body) => All("x", Real, All("y", Real,
        Implies(AtMost(Add(Sq(X), Sq(Y)), D(1)), All("b", Bool, All("c", Bool, body)))));
    private static Formula WithStrength(Formula body) => All("e", Real, Implies(In(Eta, Interval), body));
    private static Formula WithProjector(Formula body) =>
        All("P", Matrix, Implies(App("RankOneReadout", Projector), body));

    private static Formula Root()
    {
        Formula k = App("root", Eta, B);
        return WithStrength(All("b", Bool, And(App("PosSemidef", k),
            Eq(Mul(Adj(k), k), Half(Add(D(1), Mul(Z, Op("qubitZ"))))))));
    }

    private static Formula Branch()
    {
        Formula k = App("root", Eta, B);
        return WithStrength(All("x", Real, All("y", Real, All("b", Bool,
            Eq(Mul(Mul(k, State(X, Y, D(0))), Adj(k)),
                Half(State(Mul(K, X), Mul(K, Y), Z)))))));
    }

    private static Formula Joint()
    {
        Formula n = Id("n");
        Formula nx = App("coord", n, D(0)), ny = App("coord", n, D(1)), nz = App("coord", n, D(2));
        Formula signal = Add(Add(Mul(Mul(K, nx), X), Mul(Mul(K, ny), Y)),
            Mul(App("sign", B), Mul(Eta, nz)));
        Formula law = Equator(Eq(JointWeight(Eta, U, X, Y, D(0), B, C),
            Quarter(Add(D(1), Mul(App("sign", C), Br(signal))))));
        return WithProjector(WithStrength(All("U", Unitary, Some("n", Op("Axis"),
            And(Eq(App("norm", n), D(1)), And(Eq(Mul(Mul(Adj(U), Projector), U),
                App("blochMatrix", D(1), n)), law))))));
    }

    private static Formula R => App("radius", App("mean", M, NegLabel), App("mean", M, PosLabel));
    private static Formula S => App("abs", App("gap", M, NegLabel));
    private static Formula Gaps => Eq(App("gap", M, NegLabel), App("gap", M, PosLabel));
    private static Formula Bound => AtMost(Add(R, S), D(1));
    private static Formula Fit(Formula eta) =>
        Some("U", Unitary, Eq(App("table", Projector, eta, U), M));
    private static Formula RootOf(Formula b) => App("squaredStrength", R, S, b);

    private static Formula TableStrength() => WithProjector(All("m", TableType,
        WithStrength(Iff(Fit(Eta), And(Gaps, And(Bound, Some("b", Bool, Eq(Sq(Eta), RootOf(B)))))))));

    private static Formula Admissible()
    {
        Formula valid = Iff(Some("e", Real, And(In(Eta, Interval), Fit(Eta))), And(Gaps, Bound));
        Formula fiber = All("e", Real, Iff(And(In(Eta, Interval), Fit(Eta)),
            Some("b", Bool, Eq(Sqrt(RootOf(B)), Eta))));
        Formula boundary = Eq(Add(R, S), D(1));
        Formula repeated = Iff(Eq(Sqrt(RootOf(NegLabel)), Sqrt(RootOf(PosLabel))), boundary);
        Formula value = Implies(boundary, All("b", Bool, Eq(Sqrt(RootOf(B)), Sqrt(S))));
        return WithProjector(All("m", TableType, And(valid,
            Implies(Gaps, Implies(Bound, And(fiber, And(repeated, value)))))));
    }

    private static Formula NoDiscrimination()
    {
        Formula q = Id("q"), v = Id("V");
        Formula agreement = Eq(App("table", Projector, Eta, U), App("table", Projector, q, v));
        Formula law = Equator(Eq(JointWeight(Eta, U, X, Y, D(0), B, C),
            JointWeight(q, v, X, Y, D(0), B, C)));
        return WithProjector(WithStrength(All("q", Real, Implies(In(q, Interval),
            All("U", Unitary, All("V", Unitary, Implies(agreement, law)))))));
    }

    private static Formula PositiveZ() => All("P", Matrix, WithStrength(All("U", Unitary,
        Eq(Add(JointWeight(Eta, U, D(0), D(0), D(1), PosLabel, NegLabel),
                JointWeight(Eta, U, D(0), D(0), D(1), PosLabel, PosLabel)),
            Half(Add(D(1), Eta))))));
}
