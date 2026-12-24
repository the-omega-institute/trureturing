using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementConvergenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.";

    private static readonly Formula Index = F.Id("I");
    private static readonly Formula U = F.Id("U");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula C = F.Id("c");
    private static readonly Formula S = F.Id("S");
    private static readonly Formula StateMatrix = new Formula.Subscript(X, Rho);
    private static readonly Formula Matrices = new Formula.Subscript(F.Id("M"), Index);
    private static readonly Formula States = new Formula.Subscript(Seq(Mathcal, Grp(F.Id("D"))), Index);
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula PositiveTime = Add(N, D(1));
    private static readonly Formula Rate = Apply(F.Id("s"), U);
    private static readonly Formula SquaredPairRate = new Formula.Power(Rate, Add(Multiply(D(4), N), D(2)));
    private static readonly Formula Flat = Call("Flat", Apply(F.Id("B"), U));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp convergence, physical attainers and finite termination for alternating unread measurements.",
        H("Convergence of Alternating Unread Measurements"),
        Blocks(
            Paragraph(Text("For a finite label type "), Math(Index), Text(", write "), Math(Matrices),
                Text(" for its complex matrices and "), Math(Call("U", Index)), Text(" for their unitary group. The maps "),
                Math(F.Id("E")), Text(" and "), Math(new Formula.Subscript(F.Id("F"), U)),
                Text(" are the first- and second-basis pinchings, both expressed in first-basis coordinates. The pair map "),
                Math(Equal(PairMap(), Seq(new Formula.Subscript(F.Id("F"), U), Sp, Circ, Sp, F.Id("E")))),
                Text(" is Lean's pairReadout, and its powers are iterates. The component readout "), Math(Projection(X)),
                Text(" distributes the trace mass of each positive-support component uniformly over its first-basis labels.")),
            Paragraph(Text("The overlap "), Math(Apply(F.Id("B"), U)), Text(" has entries "),
                Math(new Formula.Power(new Formula.Absolute(new Formula.Subscript(U, F.Id("ji"))), D(2))),
                Text(". Its largest singular value below one is "), Math(Rate),
                Text(", with zero when there are no such modes. "), Math(Flat),
                Text(" is Lean's FlatComponents. Each full component block has constant entry equal to the reciprocal of its number of columns, with zero entries across blocks.")),
            Paragraph(Text("Lean's hsSquare is the squared Hilbert–Schmidt norm "),
                Math(Equal(HsSquared(X), Apply(Re, Call("Tr", Multiply(new Formula.Power(X, Star), X))))),
                Text(". IsLeast asserts membership and minimality in the displayed set. A real vector "),
                Math(F.Id("x")), Text(" gives the first-basis diagonal matrix "), Math(Call("Diag", F.Id("x"))),
                Text(" by entrywise inclusion into the complex scalars.")),
            Paragraph(Text("The density states "), Math(States), Text(" are Lean's DensityState on "),
                Math(Index), Text(". They are positive semidefinite and have trace one. "),
                Math(StateMatrix), Text(" is the ordinary matrix obtained from the state's CStarMatrix value by CStarMatrix.ofMatrix.symm. "
                    + "All statements quantify over finite index types, including the empty type. A positive rate forces a nonempty label type. The density-state quantifier is vacuous in the empty type, and flatness holds there.")),
            Item("pair_hilbert_schmidt_bound", "The component residual contracts in Hilbert–Schmidt norm",
                For(X, Matrices, For(N, Nat, PairBound(X, PositiveTime, SquaredPairRate, Residual(X)))),
                "Subtract the component average before applying the pair powers. The real "
                + "and imaginary parts of the residual diagonal have zero component sums. Their "
                + "squared norms are bounded by the full squared Hilbert–Schmidt norm, "
                + "and unitary conjugation preserves the output norm."),
            Item("sharp_pair_hilbert_schmidt", "The relative Hilbert–Schmidt bound is sharp",
                For(N, Nat, RelativeSharpness()),
                "A real leading subunit Gram eigenvector yields a diagonal input with zero component average. "
                + "The squared initial residual is the denominator on both domains."),
            Item("finite_pairs_iff", "A finite pair count suffices exactly at zero centered rate",
                FinitePairs(Equal(Rate, D(0))),
                "A positive singular value gives a positive sharp constant for every finite positive pair count. "
                + "At zero centered rate the first pair gives the limit."),
            Item("finite_pairs_iff_flat", "Flat support blocks characterize finite convergence",
                FinitePairs(Flat),
                "For one pair, compare its second-basis diagonal with the transported component average. "
                + "Applying both maps to a single diagonal matrix unit recovers the overlap entry and its required common value."),
            Item("tendsto_pair_readout", "Pair powers converge to uniform component averages",
                For(X, Matrices, Equal(
                    Seq(new Formula.Subscript(Lim, Seq(N, Sp, To, Sp, Infty)), Sp, PairAt(N, X)), Projection(X))),
                "The index n tends to infinity through the natural numbers. The squared error goes to zero by the geometric bound, giving convergence in Hilbert–Schmidt norm."),
            Item("pinchings_commute_iff_flat", "The pinchings commute exactly for flat overlaps",
                IffTo(Equal(
                    Seq(F.Id("E"), Sp, Circ, Sp, new Formula.Subscript(F.Id("F"), U)),
                    Seq(new Formula.Subscript(F.Id("F"), U), Sp, Circ, Sp, F.Id("E"))), Flat),
                "Commuting idempotents have an idempotent product preserving every component trace. "
                + "Conversely, the orthogonal component projection is self-adjoint for the Hilbert–Schmidt pairing, which reverses the two pinchings."),
            Item("positive_density_attains", "One positive definite density state attains the rate at every positive time",
                DensityAttainment(),
                "A real leading subunit eigenvector has zero component sums and zero trace. "
                + "Adding a sufficiently small multiple to the maximally mixed state keeps the entries positive and gives a nonzero residual. "
                + "The same state gives equality for all positive pair counts."),
            Item("finite_density_pairs_iff_flat", "State-dependent finite convergence also forces flatness",
                IffTo(For(Rho, States, ExistsIn(N, Nat,
                    Equal(PairAt(PositiveTime, StateMatrix), Projection(StateMatrix)))), Flat),
                "The pair count can depend on the state. When the subunit rate is positive, the positive definite attainer has nonzero error at every finite positive pair count."),
            Item("time_zero_rate", "Time zero depends on the starting domain",
                For(S, Call("Set", Matrices),
                    Least(For(X, S, PairBound(X, D(0), C, Residual(X))), TimeZeroConstant())),
                "At time zero the error is the initial residual itself. A nonfixed input is exactly one with positive squared residual. "
                + "A domain containing such an input requires constant one. A domain containing only fixed inputs, including the empty domain, has constant zero."),
            Item("sharp_induced_hilbert_schmidt", "The induced norm has the same sharp constant",
                For(N, Nat, Least(For(X, Matrices, PairBound(X, PositiveTime, C, X)), SquaredPairRate)),
                "Here the denominator is the squared norm of the entire input. Orthogonality splits that norm into the squared projection and residual norms. "
                + "A centered diagonal direction has zero projection, so the induced bound is sharp."))));

    private static Formula RelativeSharpness()
    {
        var x = F.Id("x");
        var diagonal = Call("Diag", x);
        return And(
            Least(For(X, Matrices, PairBound(X, PositiveTime, C, Residual(X))), SquaredPairRate),
            Least(For(x, new Formula.Power(Real, Index),
                PairBound(diagonal, PositiveTime, C, Residual(diagonal))), SquaredPairRate));
    }

    private static Formula FinitePairs(Formula criterion) =>
        And(IffTo(ExistsIn(N, Nat, For(X, Matrices,
                Equal(PairAt(PositiveTime, X), Projection(X)))), criterion),
            IffTo(For(X, Matrices, Equal(Apply(PairMap(), X), Projection(X))), criterion));

    private static Formula DensityAttainment()
    {
        var initial = HsSquared(Residual(StateMatrix));
        var equality = Equal(HsSquared(PairError(StateMatrix, PositiveTime)), Multiply(SquaredPairRate, initial));
        return ImpliesTo(Less(D(0), Rate), ExistsIn(Rho, States,
            And(Call("PosDef", StateMatrix), And(Equal(Apply(F.Id("E"), StateMatrix), StateMatrix),
                And(Less(D(0), initial), For(N, Nat, equality))))));
    }

    private static Formula TimeZeroConstant() =>
        Seq(Operatorname, Grp(F.Id("if")), Sp,
            Group(ExistsIn(X, S, NotEqual(Apply(PairMap(), X), X))), Sp,
            Operatorname, Grp(F.Id("then")), Sp, D(1), Sp, Operatorname, Grp(F.Id("else")), Sp, D(0));

    private static DocumentBlock Item(string name, string title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(FiniteLabels(For(U, Call("U", Index), formula)))),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula FiniteLabels(Formula body) =>
        Seq(Forall, Sp, Index, Colon, Sp, Mathrm, Grp(F.Id("Type")),
            Sp, OpenBracket, Call("Fintype", Index), CloseBracket,
            Sp, OpenBracket, Call("DecidableEq", Index), CloseBracket, Comma, Sp, body);
    private static Formula For(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, Member(variable, domain), Comma, Sp, body);
    private static Formula ExistsIn(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, Member(variable, domain), Comma, Sp, body);
    private static Formula Member(Formula item, Formula set) => new Formula.Relation(item, FormulaRelationOperator.MemberOf, set);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.And, Group(b));
    private static Formula IffTo(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.Iff, Group(b));
    private static Formula ImpliesTo(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Group(Formula formula) => Seq(Open, formula, Close);
    private static Formula Apply(Formula function, Formula value) => Seq(function, Open, value, Close);
    private static Formula PairMap() => new Formula.Subscript(F.Id("T"), U);
    private static Formula PairAt(Formula time, Formula input) => Apply(Seq(PairMap(), Caret, Grp(time)), input);
    private static Formula Projection(Formula input) => Apply(new Formula.Subscript(Pi, U), input);
    private static Formula Residual(Formula input) => Subtract(input, Projection(input));
    private static Formula PairError(Formula input, Formula time) => Subtract(PairAt(time, input), Projection(input));
    private static Formula HsSquared(Formula matrix) =>
        Seq(new Formula.Subscript(new Formula.Norm(matrix), Seq(Mathrm, Grp(F.Id("HS")))), Caret, Grp(D(2)));
    private static Formula PairBound(Formula input, Formula time, Formula constant, Formula denominator) =>
        Le(HsSquared(PairError(input, time)), Multiply(constant, HsSquared(denominator)));
    private static Formula Least(Formula bound, Formula constant) =>
        Call("IsLeast", Seq(OpenBrace, Member(C, Real), Sp, Mid, Sp, And(Le(D(0), C), bound), CloseBrace), constant);
}
