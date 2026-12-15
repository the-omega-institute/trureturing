using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation.PhaseRigidity;

internal sealed class PhaseChainObservableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable.";
    private static readonly LibraryNoteRef CosineMinimum =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/rastellipophekk2013phaseslips");

    public DocumentDefinition Create()
    {
        Formula n = F.Id("N"), a = F.Id("a"), b = F.Id("b"), z = F.Id("z");
        Formula i = F.Id("i"), j = F.Id("j"), t = F.Id("t"), A = F.Id("A"), e = F.Id("e");
        Formula budget = F.Id("B"), pi = Pi;
        Formula index = Call("Fin", Add(n, D(1)));
        Formula chains = Seq(index, Sp, To, Sp, Circle);
        Formula matrix = Call("Matrix", index, index, Cx);
        Formula first = Apply(z, D(0)), last = Apply(z, Call("last", n));
        Formula zi = Apply(z, i), zj = Apply(z, j);
        Formula endpoints = Call("FixedEndpoints", a, b);
        Formula angle = Call("principalAngle", a, b);
        Formula twistedAngle = Call("ite", Call("Even", n), angle, Sub(pi, angle));
        Formula lower = Call("equalStepCost", n, angle);
        Formula upper = Sub(n, Call("equalStepCost", n, twistedAngle));
        Formula overlap = Call("dotProduct", Call("star", Call("psi", i, j)),
            Call("mulVec", A, Call("psi", i, j)));
        Formula endpointFailure = Call("balancedFailure", first, last);
        Formula cap = Call("min", budget, Call("equalStepCost", n, pi));
        Formula positiveMaximum = Power(Call("sin", Mul(n, Call("arcsin", Call("sqrt", Div(cap, n))))), D(2));
        Formula maximum = Call("ite", Equal(n, D(0)), D(0), positiveMaximum);

        Formula PositiveEdges(Formula body) => All("N", Nat, Implies(Less(D(0), n), body));
        Formula WithEndpoints(Formula body) => All("a", Circle, All("b", Circle, body));
        Formula WithPair(Formula body) => All("i", index, All("j", index, body));
        Formula diagonal = Call("diagonal", Lambda(i, index, zi));
        Formula coordTests = All("i", index, Call("PreservesRay", A, Call("single", i, D(1))));
        Formula pairLaw = WithPair(Implies(Seq(i, Sp, Neq, Sp, j),
            And(Equal(Call("balancedRayFailure", A, i, j), Call("balancedFailure", zi, zj)),
                Equal(Call("balancedFailure", zi, zj), Div(Power(Call("norm", Sub(zi, zj)), D(2)), D(4))))));
        Formula feasible(Formula x) => Ex("z", chains,
            And(Le(Call("energy", z), budget), Equal(endpointFailure, x)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Adjacent balanced-ray failures give an exact fixed-endpoint interval and a sharp upper-budget law.",
            H("Exact phase-chain observable"), Blocks(
                Item("balancedFailure", "Failure for two phases",
                    WithEndpoints(Equal(Call("balancedFailure", a, b),
                        Sub(D(1), Call("normSq", Div(Add(a, b), D(2)))))),
                    "The overlap of the normalized balanced ray with its diagonal image is the mean of the two unit phases.", true),
                Item("energy", "Total adjacent failure",
                    All("N", Nat, All("z", chains, Equal(Call("energy", z),
                        Call("Sum", Lambda(j, Call("Fin", n),
                            Call("balancedFailure", Apply(z, Call("castSucc", j)), Apply(z, Call("succ", j)))))))),
                    "The two index maps send an edge j to its consecutive vertices j and j+1.", true),
                Item("principalAngle", "Principal phase separation",
                    WithEndpoints(Equal(angle, Call("angle", a, b))),
                    "The unoriented angle is taken in the real inner-product space of complex numbers. It lies between zero and pi, inclusive.", true),
                Item("equalStepCost", "Equal-step cost",
                    All("N", Nat, All("t", Reals, Equal(Call("equalStepCost", n, t),
                        Mul(n, Power(Call("sin", Div(t, Mul(D(2), n))), D(2)))))),
                    "Here N is cast to a real number. The range law uses positive N.", true),
                Item("balancedRayFailure", "Balanced-ray overlap loss",
                    All("N", Nat, All("A", matrix, WithPair(Equal(Call("balancedRayFailure", A, i, j),
                        Sub(D(1), Call("normSq", overlap)))))),
                    "For all indices i and j, psi is the sum of the two coordinate vectors divided by the square root of two. When A is unitary and the indices are distinct, psi has unit length and the expression is the probability of failing the test for its ray.", true),
                Item("balanced_failure_of_coordinate_tests", "Exact tests give the quarter-chord law",
                    All("N", Nat, All("A", matrix,
                        Implies(Seq(A, Sp, InMacro, Sp, Call("unitaryGroup", index, Cx)),
                            Implies(coordTests, Ex("z", chains, And(Equal(A, diagonal), pairLaw)))))),
                    "Coordinate-ray preservation forces the unitary to be diagonal. Unitarity makes each diagonal entry a unit phase. Conversely, the diagonal matrix of any chain of unit phases is unitary and preserves the coordinate rays. For distinct indices, evaluating the overlap gives the mean of the two phases. Its failure probability equals one quarter of the squared chord, or half of one minus the real part of the right phase times the conjugate of the left phase."),
                Item("phase_chain_image", "Exact interval at fixed endpoints",
                    PositiveEdges(WithEndpoints(Equal(Call("image", F.Id("energy"), endpoints),
                        Call("Icc", lower, upper)))),
                    "FixedEndpoints consists of chains whose values at vertices zero and N equal a and b. At zero edges this set is empty for distinct a and b. For one edge the total is the single endpoint loss, equal to the equal-step cost. For two or more edges, the angle triangle inequality bounds the sum of the edge angles from below by the endpoint angle. Scale the edge angles to sum to that angle. If one scaled angle exceeds pi/2, averaging it with another weakly lowers the cost and leaves every angle in the cosine concavity interval. Jensen's inequality gives the lower bound. Equal increments on a shortest arc attain it. Rastelli, Pop and Hekking, equations (5)–(8), give the matching classical cosine minimum. Multiplying vertex j by the jth power of minus one complements every edge cost. It preserves the terminal phase for even N and negates it for odd N, when the principal angle becomes pi minus the original angle. Applying this change to a minimizing chain gives the upper endpoint. Interpolating along a circle arc at each vertex joins the two chains with both endpoints fixed. Continuity gives every total between their costs."),
                Item("sharp_budget_attainment", "Sharp endpoint failure under a total budget",
                    All("N", Nat, All("B", Reals, Implies(Le(D(0), budget),
                        And(feasible(maximum), All("e", Reals, Implies(feasible(e), Le(e, maximum))))))),
                    "At N = 0 there is a single vertex, the edge sum is empty, and a constant chain attains the greatest endpoint loss of zero. For N > 0 the endpoint indices are distinct. Invert the equal-step cost on the principal-angle interval, clipping the budget at the antipodal cost. Choose a shortest arc with that endpoint angle and divide it into equal increments to attain the greatest feasible endpoint failure."))));
    }

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Cx => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Circle => F.Id("Circle");
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Lambda(Formula x, Formula type, Formula body) =>
        Seq(Open, x, Colon, Sp, type, Sp, Mapsto, Sp, body, Close);
    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), type, body);
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.Exists, name, type, body);
    private static Formula Equal(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Less(Formula x, Formula y) => Seq(x, Sp, Lt, Sp, y);
    private static Formula Le(Formula x, Formula y) => Seq(x, Sp, Leq, Sp, y);
    private static Formula Implies(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula And(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Apply(Formula x, Formula y) => Seq(x, Open, y, Close);
    private static Formula Add(Formula x, Formula y) => Seq(x, Sp, Plus, Sp, y);
    private static Formula Sub(Formula x, Formula y) => Seq(x, Sp, Minus, Sp, y);
    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);
    private static Formula Div(Formula x, Formula y) => Seq(Frac, Grp(x), Grp(y));
    private static Formula Power(Formula x, Formula y) => Seq(x, Caret, Grp(y));
    private static DocumentBlock Item(string name, string title, Formula formula, string prose,
        bool definition = false) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            name == "phase_chain_image" ? AssessedProvenance.FromRepo(CosineMinimum)
                : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            definition ? DescribeRole.Definition : DescribeRole.Theorem);
}
