using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class FuksJinRule56528Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Recurrence/fuksjin2020numberconserving");
    private static readonly Formula P = F.Id("p"), B = F.Id("b"), N = F.Id("n");
    private static readonly Formula Q = Subtract(D(1), P);
    private static readonly Formula R = Power(Parenthesized(Q), D(2));
    private static readonly Formula E = Op("eta", P);
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Interior = Seq(D(0), Sp, Lt, Sp, P, Sp, Lt, Sp, D(1));
    private static readonly Formula ZeroState = Tuple(D(1), D(1), D(0));
    private static readonly Formula OneState = Tuple(D(0), D(0), D(0));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Rule 56528 local-structure approximations from Bernoulli data converge for every real density in [0,1].",
        H("The Bernoulli basin for Rule 56528"),
        Blocks(
            Paragraph(Text("Fukś and Jin use the three coordinates x, y and z for the local-structure approximations to the probabilities of 00, 000 and 010. The zero density is q = 1 − p. Equation (17) uses the exact constant pq⁴ for the probability of 00100. The four remaining longer words use the Bayesian overlap products in Eq. (18). Each carries the shared pair 01 or 10, both with probability q − x. The last two words also carry 11, with probability x − 1 + 2p.")),
            Theorem("triangle-step", "triangle_step", "Invariance and contraction of the triangle",
                TriangleFormula(),
                "Write r = q², A = (q − x)/p and W = (q − x − z)/p. On the plane x − y = pr, use u = A − r and d = W − r(1 − A). The triangle is u ≥ 0, d ≥ 0 and E = (1 − r)u + d ≤ p²q(2 + q). Inside it, A lies between r and M = 2q/(1 + q), while W lies between r(1 − A) and 1 − A. These intervals yield the two divisor bounds and justify cancelling the overlap products into Eq. (19).",
                "With s = W/A, the update is A′ = A + δ and W′ = W − δ − T, where δ = r(s − 1 + r) and T = ru s²/(1 − A). The identity u′ = (u² + rd)/A gives u′ ≥ 0. The upper bound on W gives d′ ≥ [(1 − r/A)² + r²/A]d + ru²/A². The energy drops by T, which is at least r³(1 − M)u/M². Since u′ ≥ (r/M)d, two losses control the full energy with η = r⁴(1 − M)/M³."),
            Theorem("endpoint-orbits", "endpoint_orbits", "Constant endpoint orbits",
                EndpointFormula(),
                "Both endpoint inputs have q − x = 0. The overlap denominators for 0010, 0100, 00110 and 001100 therefore vanish, and the rule in Eq. (18) assigns the value zero to all four terms. With pq⁴ = 0, Eq. (17) fixes the starting triple at either endpoint."),
            Theorem("bernoulli-basin", "result", "Convergence from Bernoulli data",
                ResultFormula(),
                "The orbit starts at (q², q³, pq²) and uses the overlap recurrence, which equals Eq. (19) at every interior iterate. There u₀ = pq and d₀ = p²q, so the starting energy equals p²q(2 + q). Invariance places every subsequent triple in the same triangle and the bound 0 < η < 1 holds for the fixed density.",
                "Combining the decrease every two steps with one-step nonincrease bounds the energy at time n by (1 − η) raised to the integer part of n/2, times the initial energy. Thus u and d tend to zero. Transforming back to the three block coordinates gives (q − pq², q − 2pq², pq⁴), the limit in Eq. (20). The endpoint orbits give the same formula at p = 0 and p = 1.")
        )));

    private static DocumentBlock Theorem(string id, string name, string title,
        Formula statement, params string[] explanations) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks([.. explanations.Select(explanation => Paragraph(Text(explanation)))]),
            DescribeRole.Theorem,
            name == "result"
                ? new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fuks-jin-rule-56528-bernoulli-basin"), ResolutionKind.Proved)
                : null);

    private static Formula TriangleFormula()
    {
        Formula next = Update(9, B);
        return new Formula.Aligned([
            Seq(All(P, Reals), All(B, Op("Blocks")), Interior, Sp, Land, Sp,
                Plane(B), Sp, Land, Sp, Triangle(B), Sp, Longrightarrow),
            AndNext(LE(Multiply(P, R), Divisor(0, 1, P, B))),
            AndNext(LE(new Formula.Fraction(Power(P, D(2)), Add(D(1), Parenthesized(Q))), Divisor(1, 1, P, B))),
            AndNext(Equal(Update(7, B), next)),
            AndNext(Plane(next)),
            AndNext(Triangle(next)),
            LE(Energy(Update(9, next)), Multiply(Parenthesized(Subtract(D(1), E)), Energy(B)))
        ]);
    }

    private static Formula EndpointFormula() => new Formula.Aligned([
        AndNext(Parenthesized(Seq(All(N, Naturals), Equal(Op("orbit", D(0), N), ZeroState),
            Sp, Land, Sp, Equal(Op("orbit", D(1), N), OneState)))),
        AndNext(Op("EndpointRule", D(0), ZeroState)),
        AndNext(Op("EndpointRule", D(1), OneState)),
        AndNext(Equal(Divisor(1, 1, D(0), ZeroState), D(0))),
        Equal(Divisor(1, 1, D(1), OneState), D(1))
    ]);

    private static Formula ResultFormula() => new Formula.Aligned([
        Seq(Forall, Sp, P, Sp, InMacro, Sp, Seq(OpenBracket, D(0), Comma, D(1), CloseBracket), Comma),
        AndNext(Op("Tendsto", Op("orbit", P), F.Id("atTop"), Op("nhds", Op("target", P)))),
        Parenthesized(Seq(Interior, Sp, Implies, Sp, Op("InteriorBasin", P)))
    ]);

    private static Formula Plane(Formula b) => Equal(
        Subtract(Op("fst", b), Op("fst", Op("snd", b))), Multiply(P, R));

    private static Formula Triangle(Formula b) => Op("Triangle", P,
        Op("fst", Op("coordinates", P, b)), Op("snd", Op("coordinates", P, b)));

    private static Formula Energy(Formula b) => Op("energy", P,
        Op("fst", Op("coordinates", P, b)), Op("snd", Op("coordinates", P, b)));

    private static Formula Update(byte digit, Formula b) =>
        Apply(Seq(Operatorname, Grp(Seq(F.Id("eq"), D(1, digit)))), P, b);

    private static Formula Divisor(byte first, byte second, Formula p, Formula b) =>
        Apply(Seq(Operatorname, Grp(Seq(F.Id("divisor"), D(first, second)))), p, b);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula LE(Formula left, Formula right) => Seq(left, Sp, Leq, Sp, right);
    private static Formula All(Formula v, Formula type) => Seq(Forall, Sp, v, Sp, Colon, Sp, type, Comma, Sp);
    private static Formula AndNext(Formula clause) => Seq(clause, Sp, Land);
    private static Formula Tuple(Formula x, Formula y, Formula z) => Parenthesized(Seq(x, Comma, y, Comma, z));
    private static Formula Op(string name, params Formula[] arguments) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), arguments);

    private static Formula Apply(Formula op, params Formula[] arguments)
    {
        var separated = new List<Formula>();
        foreach (var argument in arguments)
        {
            if (separated.Count > 0)
                separated.Add(Comma);
            separated.Add(argument);
        }
        return arguments.Length == 0 ? op : Seq(op, Parenthesized(Seq([.. separated])));
    }
}
