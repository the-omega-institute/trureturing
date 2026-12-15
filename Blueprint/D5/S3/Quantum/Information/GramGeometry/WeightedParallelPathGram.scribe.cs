using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class WeightedParallelPathGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.";
    private static readonly Formula N = F.Id("n"), P = F.Id("P"), J = F.Id("j"),
        Z = F.Id("z"), Dm = F.Id("d"), R = F.Id("r"), V = F.Id("v"),
        Nat = Seq(Mathbb, Grp(F.Id("N"))), Real = Seq(Mathbb, Grp(F.Id("R"))),
        Complex = Seq(Mathbb, Grp(F.Id("C")));
    private static readonly Formula S = Call("leftGap", P), T = Call("rightGap", P),
        Total = Call("total", P), Cap = Call("sqrt", Mul(S, T)),
        Count = Sum(J, N, Add(Call("m", P, J), D(1)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two orthogonal endpoints are shared by finitely many paths with disjoint interiors.",
        H("Feasibility and dimension of weighted parallel-path Gram matrices"),
        Blocks(
            Paragraph(Text("Each path has at least two edges. A member of Paths(n) gives strictly positive edge moduli and m(j) + 1 interior labels on branch j. The model uses the dependent disjoint union of these labels and two endpoint labels. The terminal overlap points from the last interior vertex to the right endpoint and carries the phase z(j). The preceding overlaps are positive real. The Gram diagonal is one and each nonedge entry is zero.")),
            Paragraph(Text("For arbitrary nonzero oriented overlaps, the normalization used in the manuscript is a diagonal phase change. Fix the two endpoint phases to one. For each internal vertex use the conjugate of the product of the unit phases on its incoming prefix. Under the congruence that multiplies by the adjoint of this diagonal unitary on the left and by the unitary on the right, the prefix phases cancel on each preceding edge and the terminal phase is the unit phase of the full path product. The statements below use the normalized model.")),
            Paragraph(Text("Write G(P,z) for the normalized Gram matrix. If a branch interior has determinant D, leading and trailing principal cofactors L and R, and interior edge product C, its left and right diagonal losses are a squared times R/D and c squared times L/D. The unsigned coupling rho is acC/D. For one interior label the cofactors and product are one. The gaps subtract the respective sums of losses from one. The resultant W(P,z) sums the couplings multiplied by the phases and the signs (-1) to the power m(j). The total is the sum of the unsigned couplings.")),
            Node("stacked_schur", "Additivity of the attachment matrices",
                ForPaths(ForPhase(Imp(All(J, Fin(N), Call("IsUnit", Block(J))),
                    Equal(Sandwich(Stack(), Call("blockDiagonal", P)),
                        Sum(J, N, Sandwich(Edge(J), Block(J))))))),
                "B(P,j) is the branch interior, E(P,z,j) contains its two attachments, and A(P,z) is their vertical stack. The inverse of the block diagonal is the block diagonal of inverses. Expanding over the dependent interior index gives the sum of two-by-two matrices."),
            Node("feasible_iff", "Feasibility at fixed phases",
                ForPaths(ForUnitPhase(Iff(Call("PSD", Gram(Z)), FixedConditions()))),
                "A positive semidefinite full matrix restricts to each one-path Gram. After a diagonal congruence at the right endpoint, the weighted cycle interior theorem at closing weight zero makes each interior positive definite. The trailing and leading cofactors give the two diagonal losses. The corner cofactor gives the signed coupling. The Schur complement has diagonals leftGap and rightGap and upper-right entry minus the resultant. The general Schur and two-by-two positivity criteria apply to this residual."),
            Node("rank_eq_add_residual", "Rank after elimination",
                ForPaths(ForUnitPhase(Imp(InteriorPositive(), Equal(Call("rank", Gram(Z)), FixedRank())))),
                "Invertible block elimination adds the number of interior labels to the rank of the common endpoint residual. This rank identity requires positive definite interiors and applies also outside the feasible region."),
            Node("realization_iff", "Fixed-phase realization dimension",
                ForPaths(ForUnitPhase(All(Dm, Nat, Iff(UnitGram(Z), And(FixedConditions(), Le(FixedRank(), Dm)))))),
                "Under the fixed-phase feasibility conditions, the rank after elimination is the least ambient complex dimension. The Gram factor realizes this rank and the unit diagonal gives unit vectors."),
            Node("rank_cases", "The three residual ranks",
                ForPaths(ForUnitPhase(Imp(Call("PSD", Gram(Z)),
                    And(Par(Iff(RankIs(Add(Count, D(2))), Lt(Radius(Z), Cap))),
                        Par(Iff(RankIs(Add(Count, D(1))), And(Equal(Radius(Z), Cap), Lt(D(0), Add(S, T))))),
                        Par(Iff(RankIs(Count), ZeroGaps())))))),
                "On the feasible region, the two-by-two rank theorem gives the three possibilities for the residual. A strict determinant inequality gives two, equality with positive diagonal sum gives one, and two zero diagonals give zero."),
            Node("attainable_radius_iff", "The attained radius interval",
                ForPaths(Imp(InteriorPositive(), All(R, Real, Iff(
                    Some(Z, PhaseType(N), And(UnitPhases(Z, N), Equal(Radius(Z), R))),
                    And(Le(D(0), R), Le(R, Total), Balance(R)))))),
                "The summands have lengths rho(P,j). The triangle inequality gives the upper and lower bounds. For the converse, append a segment of the prescribed radius and apply BalancedPlanarClosure.result to the augmented lengths. Dividing the realized segments by the signed nonzero couplings recovers unit phases."),
            Node("free_feasible_iff", "Feasibility with free phases",
                ForPaths(Iff(Some(Z, PhaseType(N), And(UnitPhases(Z, N), Call("PSD", Gram(Z)))), FreeConditions())),
                "With nonnegative gaps, the capacity is the square root of their product. The radius interval intersects the feasible radii exactly under the displayed balance condition. The radius given by the smaller of the capacity and total coupling attains feasibility."),
            Node("free_realization_iff", "Free-phase realization dimension",
                ForPaths(All(Dm, Nat, Iff(Some(Z, PhaseType(N), And(UnitPhases(Z, N), UnitGram(Z))),
                    And(FreeConditions(), Le(Add(Count, MinimumResidualRank()), Dm))))),
                "With two zero gaps the minimal residual rank is zero. With positive diagonal sum it is one if the capacity is attainable, and two if the capacity exceeds the total coupling. Choosing the smaller of the capacity and total coupling attains these bounds."),
            Node("pairwise_positive_global_impossible", "Pair restrictions and global obstruction",
                PairwiseExample(),
                "The three two-edge branches have attachment pairs (1/sqrt(3), 1/sqrt(3)), (3/4, 1/8), and (1/8, 3/4). At phases (1, -1, -1) each two-branch principal restriction is positive definite. The same assignment attains the lower radius bound 7/48, which exceeds the full residual capacity 17/192."),
            Node("uniform_complex_rank_three_no_real_signs", "Complex phases and real signs",
                UniformExample(),
                "All six attachment moduli are 1/sqrt(3). The phases (1, omega, conjugate(omega)), with omega = (-1 + i sqrt(3))/2, cancel the resultant. Both residual diagonals are zero. Each real sign assignment gives a nonzero sum of three signed terms, so it fails positivity."))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("weighted-parallel-path-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula And(params Formula[] clauses) => Par(Seq(clauses
        .SelectMany((clause, i) => i == 0 ? new[] { clause } : new[] { Sp, Land, Sp, clause }).ToArray()));
    private static Formula Not(Formula f) => Seq(Neg, Sp, Par(f));
    private static Formula All(Formula x, Formula type, Formula body) =>
        Par(Seq(Forall, Sp, Par(Seq(x, Colon, Sp, type)), Comma, Sp, Par(body)));
    private static Formula Some(Formula x, Formula type, Formula body) =>
        Par(Seq(Exists, Sp, Par(Seq(x, Colon, Sp, type)), Comma, Sp, Par(body)));
    private static Formula Sum(Formula x, Formula n, Formula value) =>
        Seq(new Formula.Subscript(F.Sum, Seq(x, Colon, Fin(n))), Sp, Par(value));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Arrow(Formula a, Formula b) => Seq(a, Sp, To, Sp, b);
    private static Formula PhaseType(Formula n) => Arrow(Fin(n), Complex);
    private static Formula ForPaths(Formula f) => All(N, Nat, All(P, Call("Paths", N), f));
    private static Formula ForPhase(Formula f) => All(Z, PhaseType(N), f);
    private static Formula ForUnitPhase(Formula f) => ForPhase(Imp(UnitPhases(Z, N), f));
    private static Formula UnitPhases(Formula z, Formula n) =>
        All(J, Fin(n), Equal(Call("abs", new Formula.Apply(z, [J])), D(1)));
    private static Formula Block(Formula j) => Call("B", P, j);
    private static Formula Edge(Formula j) => Call("E", P, Z, j);
    private static Formula Stack() => Call("A", P, Z);
    private static Formula Sandwich(Formula a, Formula b) => Mul(Mul(
        Seq(a, Caret, Grp(Star)), Seq(b, Caret, Grp(Minus, D(1)))), a);
    private static Formula Gram(Formula z) => Call("G", P, z);
    private static Formula Resultant(Formula p, Formula z) => Call("W", p, z);
    private static Formula Radius(Formula z) => Call("abs", Resultant(P, z));
    private static Formula InteriorPositive() => All(J, Fin(N), Call("PD", Block(J)));
    private static Formula FixedConditions() => And(InteriorPositive(), Le(D(0), S), Le(D(0), T),
        Le(Seq(Radius(Z), Caret, Grp(D(2))), Mul(S, T)));
    private static Formula FixedRank() => Add(Count, Call("rank", Call("residual", S, T, Resultant(P, Z))));
    private static Formula RankIs(Formula k) => Equal(Call("rank", Gram(Z)), k);
    private static Formula UnitGram(Formula z)
    {
        var i = F.Id("i");
        var labels = Call("Vertex", P);
        return Some(V, Arrow(labels, Seq(Complex, Caret, Grp(Dm))),
            And(All(i, labels, Equal(Call("norm", new Formula.Apply(V, [i])), D(1))),
                Equal(Call("gram", V), Gram(z))));
    }
    private static Formula Balance(Formula radius) =>
        All(J, Fin(N), Le(Mul(D(2), Call("rho", P, J)), Add(Total, radius)));
    private static Formula FreeConditions() => And(InteriorPositive(), Le(D(0), S), Le(D(0), T), Balance(Cap));
    private static Formula ZeroGaps() => And(Equal(S, D(0)), Equal(T, D(0)));
    private static Formula MinimumResidualRank() => Call("if", ZeroGaps(), D(0),
        Call("if", Le(Cap, Total), D(1), D(2)));

    private static Formula PairwiseExample()
    {
        var adverse = Seq(Operatorname, Grp(F.Id("adverse")));
        var phases = Seq(Operatorname, Grp(F.Id("adversePhase")));
        var i = F.Id("i");
        var pairs = All(i, Fin(D(3)), All(J, Fin(D(3)), Imp(Lt(i, J),
            Call("PD", Call("principalPair", Call("G", adverse, phases), i, J)))));
        var gap = new Formula.Fraction(D(1, 7), D(1, 9, 2));
        var radius = new Formula.Fraction(D(7), D(4, 8));
        return And(pairs, Equal(Call("leftGap", adverse), gap), Equal(Call("rightGap", adverse), gap),
            Equal(Call("abs", Resultant(adverse, phases)), radius),
            All(Z, PhaseType(D(3)), Imp(UnitPhases(Z, D(3)),
                And(Le(radius, Call("abs", Resultant(adverse, Z))), Not(Call("PSD", Call("G", adverse, Z)))))));
    }

    private static Formula UniformExample()
    {
        var uniform = Seq(Operatorname, Grp(F.Id("uniform")));
        var phases = Seq(Operatorname, Grp(F.Id("cubePhases")));
        var w = F.Id("w");
        var wj = new Formula.Apply(w, [J]);
        var signs = All(J, Fin(D(3)), Seq(Equal(wj, D(1)), Sp, Lor, Sp, Equal(wj, Seq(Minus, D(1)))));
        var gram = Call("G", uniform, phases);
        return And(UnitPhases(phases, D(3)), Call("PSD", gram), Equal(Call("rank", gram), D(3)),
            All(w, PhaseType(D(3)), Imp(signs, Not(Call("PSD", Call("G", uniform, w))))));
    }
}
