using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels.ProjectionDiagnostics;

internal sealed class MonitoredTwoPhaseDeadlineDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumChannels/ProjectionDiagnostics/";
    private const string Prefix = Owner + "MonitoredTwoPhaseDeadline.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two eigenvector slots give exact monitored returns and sharp deadlines.",
        H("Monitored return at a fixed eigenphase gap"),
        Blocks(
            Paragraph(Text("Let U be a unitary on a complete complex Hilbert space. Fix orthonormal "
                + "vectors e and f with Ue = lambda e and Uf = mu f. The eigenvalues may coincide. "
                + "Use the actual frozen monitored return protocol, which tests the line through the "
                + "unit preparation v after each unitary step. Write S(v,n) for its survival probability "
                + "and P(v,n) for its first-return probability at positive probe n, with U fixed.")),
            Paragraph(Text("A preparation has v = x e + y f with complex amplitudes and squared moduli "
                + "summing to one. The weight p is the squared modulus of x, g is the squared norm of "
                + "lambda minus mu divided by four, and r = 4p(1-p)g is the first-miss probability.")),
            Describe.Lean(
                DescribeId.Create("two-phase-law"),
                DeclarationHandle.Create(Prefix + "two_phase_law"),
                H("Exact survival and first-return laws"),
                StatementSource.FromAuthor(Law()),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/yin2019largefluctuations"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/wang2024firsthitting")),
                Blocks(
                    Paragraph(Text("Within the invariant plane, w = -conj(y)e + conj(x)f is unit "
                        + "and orthogonal to v. Subtracting the singleton projection sends Uv and Uw "
                        + "to multiples of w, with coefficients xy(mu-lambda) and "
                        + "conj(y)y lambda + conj(x)x mu. The first coefficient has squared modulus r. "
                        + "The squared projection of Uw onto v is also r, so the second coefficient "
                        + "has squared modulus 1-r by the orthogonal norm split. Induction on the actual "
                        + "monitored history gives the survival law. Frozen monitored conservation then "
                        + "gives both first-return formulas by differences.")),
                    Paragraph(Text("At r = 0 return is certain at probe one. At r = 1 the first return "
                        + "is certain at probe two. Yin et al., Section II B, Equations (8)–(11), give "
                        + "the same positive-gap law by specializing to two occupied phases and "
                        + "expanding the generating function. Wang et al., published Section 7.1.1, "
                        + "Equation (11), give its geometric structure for the effective two-level "
                        + "zero-flux on-site model."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sharp-deadline"),
                DeclarationHandle.Create(Prefix + "sharp_deadline"),
                H("Sharp fixed-gap survival and all equality weights"),
                StatementSource.FromAuthor(Deadline()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix the same U, e and f and any natural deadline N at least one. "
                        + "Put rStar = min(g, 1/N) and B = rStar(1-rStar)^(N-1). The bound and both "
                        + "equality statements apply to every normalized pair of amplitudes. The "
                        + "existential clause asserts a unit preparation made from the same pair "
                        + "which attains B.")),
                    Paragraph(Text("The chord bound gives 0 <= g <= 1 and weight normalization gives "
                        + "0 <= r <= g. For N = 1 the objective is linear. For N at least two its "
                        + "derivative in the interior is (1-r)^(N-2) times (1-Nr). Strict monotonicity "
                        + "on the closed intervals on either side of 1/N, including their endpoints, "
                        + "makes rStar the unique optimal miss probability.")),
                    Paragraph(Text("Every miss probability in the closed interval from zero to g is attainable. "
                        + "For g > 0 the equality weights solve the quadratic shown above. "
                        + "They coalesce at p = 1/2 when g <= 1/N and give two symmetric weights "
                        + "when g > 1/N. Real square root amplitudes for p and 1-p give unit "
                        + "preparations with the desired weight. Relative phase is unrestricted. "
                        + "At g = 0 all normalized preparations tie with zero survival."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("excess-probes"),
                DeclarationHandle.Create(Prefix + "excess_probes"),
                H("Expected excess probes"),
                StatementSource.FromAuthor(Excess()),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/grunbaum2013recurrence")),
                Blocks(
                    Paragraph(Text("For a natural deadline N at least one, X is zero at r = 0 and "
                        + "equals (1-r)^(N-1) for positive r. The two convergent series give the same "
                        + "X. In the weighted first-return series, a return at N+n+1 contributes "
                        + "n+1 excess probes and a return at or before N contributes zero. "
                        + "The ordinary geometric sum and its version weighted by n+1 give the "
                        + "two formulas directly.")),
                    Paragraph(Text("For every other normalized preparation vPrime from the same "
                        + "pair, let rPrime be its first-miss probability. When N is at least two "
                        + "and 0 < r < rPrime, the tail sum for vPrime is strictly smaller than X. "
                        + "At N = 1 every positive miss gives X = 1. At any positive deadline the "
                        + "zero-miss preparation gives X = 0. The finite-resolution conditional mean "
                        + "in Wang et al., Equation (12), instead averages return times detected by "
                        + "the cutoff."))),
                DescribeRole.Theorem),
            Paragraph(Text("In section 7.3 of Quantum Geometry, the example First-Return Statistics "
                + "of a Rotating Qubit (ex-first-return-qubit) uses a Bloch step delta about the X axis "
                + "and the initial "
                + "coordinate vector. The two X-eigenvectors have equal weights and eigenphases "
                + "with arguments plus and minus delta/2, giving g = r = sin(delta/2)^2. "
                + "This is the equal-weight rotation of Grunbaum et al., Example 2, Equation (48), "
                + "with their rotation parameter equal to delta/2 in the phase pair. Their "
                + "Theorem 2 gives mean two for two distinct occupied phases. Here the first-return "
                + "law and the N = 1 excess also give mean two for r > 0 and mean one at r = 0.")),
            Paragraph(Text("At the fixed gap g = 1, unit square root preparations with weights "
                + "(1-sqrt(4/5))/2 and (1-sqrt(1/5))/2 yield r = 1/5 and r = 4/5 respectively. "
                + "Their first-probe survival probabilities are 1/5 and 4/5, both second-probe "
                + "probabilities are 4/25, and their third-probe probabilities are 16/125 and "
                + "4/125. The deadline ranking reverses while the mean is two for both."))),
        [DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(
            Owner + "MonitoredReturnConservation"))]));

    private static Formula Par(params Formula[] args) => Seq(Open, Seq(args), Close);
    private static Formula Pow(Formula x, Formula n) => Seq(x, Caret, Grp(n));
    private static Formula Div(Formula x, Formula y) => Seq(Frac, Grp(x), Grp(y));
    private static Formula NormSq(Formula x) => Pow(new Formula.Norm(x), D(2));
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Or(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Or, y);
    private static Formula BothWays(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);
    private static Formula If(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Bind(FormulaQuantifier q, string name, Formula domain, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), domain, body);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula K => F.Id("k");
    private static Formula N => F.Id("N");
    private static Formula R => F.Id("r");
    private static Formula V => F.Id("v");
    private static Formula RStar => Seq(R, Underscore, Grp(Star));
    private static Formula Index(Formula n, int offset) => Seq(n, Plus, D((byte)offset));
    private static Formula Tail(Formula r, Formula n) => Seq(r, Sp, Pow(Par(D(1), Minus, r), n));
    private static Formula S(Formula n) => Call("S", V, n);
    private static Formula P(Formula n) => Call("P", V, n);

    private static Formula Law() => Disp(And(
        Bind(FormulaQuantifier.ForAll, "k", Naturals, Equal(S(Index(K, 1)), Tail(R, K))),
        And(Equal(P(D(1)), Seq(D(1), Minus, R)),
            Bind(FormulaQuantifier.ForAll, "k", Naturals,
                Equal(P(Index(K, 2)), Seq(Pow(R, D(2)), Sp, Pow(Par(D(1), Minus, R), K)))))));

    private static Formula Prepared(Formula body, FormulaQuantifier q)
    {
        Formula x = F.Id("x"), y = F.Id("y");
        Formula normalized = Equal(Seq(NormSq(x), Plus, NormSq(y)), D(1));
        return Bind(q, "x", Complexes, Bind(q, "y", Complexes,
            q == FormulaQuantifier.ForAll ? If(normalized, body) : And(normalized, body)));
    }

    private static Formula Deadline()
    {
        Formula g = F.Id("g"), p = F.Id("p"), b = F.Id("B");
        Formula equal = Equal(S(N), b);
        Formula root = Seq(Sqrt, Grp(D(1), Minus, Div(RStar, g)));
        Formula roots = Or(Equal(p, Div(Seq(D(1), Minus, root), D(2))),
            Equal(p, Div(Seq(D(1), Plus, root), D(2))));
        return Disp(And(Prepared(And(Seq(S(N), Le, Sp, b),
                    And(BothWays(equal, Equal(R, RStar)),
                        If(Seq(D(0), Lt, g), BothWays(equal, roots)))), FormulaQuantifier.ForAll),
            Prepared(And(Equal(new Formula.Norm(V), D(1)), equal), FormulaQuantifier.Exists)));
    }

    private static Formula Excess()
    {
        Formula n = F.Id("n"), x = F.Id("X");
        Formula index = Seq(N, Plus, n);
        Formula map = Seq(Par(n, Colon, Naturals), Mapsto, Sp);
        Formula first = Call("HasSum", Seq(map, S(index)), x);
        Formula second = Call("HasSum", Seq(map, Par(Index(n, 1)), Cdot, P(Index(index, 1))), x);
        Formula xPrime = F.Id("xPrime"), yPrime = F.Id("yPrime");
        Formula vPrime = F.Id("vPrime"), rPrime = F.Id("rPrime");
        Formula weight = NormSq(xPrime);
        Formula preparation = Seq(xPrime, Sp, F.Id("e"), Plus, yPrime, Sp, F.Id("f"));
        Formula miss = Seq(D(4), Sp, weight, Sp, Par(D(1), Minus, weight), Sp, F.Id("g"));
        Formula otherTail = Call("S", vPrime, index);
        Formula order = If(And(Seq(D(2), Le, Sp, N), And(Seq(D(0), Lt, R), Seq(R, Lt, rPrime))),
            Seq(Sum, Underscore, Grp(n, Eq, D(0)), Caret, Grp(Infty), Sp, otherTail, Lt, x));
        Formula comparison = Seq(Operatorname, Grp(F.Id("let")), Sp,
            Equal(vPrime, preparation), Comma, Sp, Equal(rPrime, miss), Comma, Sp, order);
        Formula hxy = Equal(Seq(weight, Plus, NormSq(yPrime)), D(1));
        return Disp(And(first, And(second,
            Bind(FormulaQuantifier.ForAll, "xPrime", Complexes,
                Bind(FormulaQuantifier.ForAll, "yPrime", Complexes, If(hxy, Par(comparison)))))));
    }
}
