using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class DistinctPrimeGridMixingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact average mixing on Cartesian products of paths with distinct odd prime denominators.",
        H("Uniform average mixing on distinct odd prime path grids"),
        Blocks(
            Describe.Lean(DescribeId.Create("distinct-odd-prime-native-uniform-mixing"),
                DeclarationHandle.Create(Prefix + "DistinctPrimeGridMixing.distinct_odd_prime_native_uniform_mixing"),
                H("One positive-time law for the native grid"),
                StatementSource.FromAuthor(Disp(GridLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For distinct odd primes p and q, set n = p − 1 and m = q − 1. The matrix A is the complex adjacency of the Cartesian graph product Pₙ □ Pₘ. For a path of size K the modes r in Fin K have eigenvalues λ_K(r) = 2 cos(π(val(r)+1)/(K+1)). The target T_K(r,s) is 1 when r = s, −1/K for distinct indices of the same parity, and 0 for opposite parities.")),
                    Paragraph(Text("The same finite probability law on distinct strictly positive times satisfies every ordered product cosine moment and every native matrix entry equation. Natural-number division gives the displayed support cap. The ordered mode pairs include diagonal pairs, and u and v range independently over all vertices.")),
                    Paragraph(Ref(Prefix + "DistinctPrimePhaseRelations.closure_positive_primeGridOrbit"),
                        Text(" gives the equal-product phase constraint. The shared rotation law has this support and supplies both marginal targets and their joint moments. On the support, the centered joint moment vector has barycenter zero. Intrinsic-interior transfer puts the uncentered target in the convex hull of the strictly positive-time readouts.")),
                    Paragraph(Ref(Prefix + "PositiveTimeConvexity.exists_positive_time_law_of_mem_convexHull"),
                        Text(" extracts strictly positive weights on distinct times. The two signed even-mode families have (n/2)² and (m/2)² coordinates. Their two marginal families and all cross products require at most one plus the sum of these three coordinate counts. The path gap representation restores every ordered full-spectrum pair.")),
                    Paragraph(Ref(Prefix + "CartesianUniformMixing.uniform_cartesian_average_of_product_moments"),
                        Text(" gives the entry equation after identifying the native Cartesian adjacency.")),
                    Paragraph(Text("This supplies an infinite graph family for Viren’s question on uniform average mixing. [Viren, §7, fourth question](https://arxiv.org/html/2612.12347v1#S7.p3.1)"))),
                DescribeRole.Theorem))));

    private static Formula GridLaw()
    {
        Formula p = F.Id("p"), q = F.Id("q"), n = F.Id("n"), m = F.Id("m");
        Formula k = F.Id("k"), t = F.Id("t"), w = F.Id("w"), j = F.Id("j");
        Formula r = F.Id("r"), s = F.Id("s"), c = F.Id("c"), d = F.Id("d");
        Formula u = F.Id("u"), v = F.Id("v");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N"))), reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula left = Call("Fin", n), right = Call("Fin", m), atom = Call("Fin", k);
        Formula vertices = Seq(left, Sp, Times, Sp, right);
        Formula time = At(t, j), weight = At(w, j), sum = At(Sum, Seq(j, Sp, InMacro, Sp, atom));
        Formula bound = Multiply(Add(D(1), QuarterSquare(n)), Add(D(1), QuarterSquare(m)));
        Formula target = Multiply(Apply(At(F.Id("T"), n), r, s), Apply(At(F.Id("T"), m), c, d));
        Formula adjacency = At(F.Id("A"), Seq(n, Comma, m));
        Formula exponent = Seq(Sp, F.Id("i"), Sp, time, Sp, adjacency);
        Formula entry = At(Seq(Open, Exp, Open, exponent, Close, Close), Seq(u, Comma, v));
        Formula probability = new Formula.Power(new Formula.Absolute(entry), D(2));

        return new Formula.Aligned([
            Seq(Forall, Sp, p, Comma, Sp, q, Comma, Sp, n, Comma, Sp, m, Sp, InMacro, Sp, naturals,
                Comma, Sp, Open, Call("Prime", p), Sp, Land, Sp, Call("Prime", q), Sp, Land, Sp,
                Call("Odd", p), Sp, Land, Sp, Call("Odd", q), Sp, Land, Sp, p, Sp, Neq, Sp, q),
            Seq(Quad, Sp, Land, Sp, n, Sp, Eq, Sp, p, Sp, Minus, Sp, D(1), Sp, Land, Sp,
                m, Sp, Eq, Sp, q, Sp, Minus, Sp, D(1), Close),
            Seq(Longrightarrow, Sp, Exists, Sp, k, Sp, InMacro, Sp, naturals, Comma, Sp,
                Exists, Sp, t, Comma, Sp, w, Colon, Sp, atom, Sp, To, Sp, reals, Comma),
            Seq(Quad, Sp, D(1), Sp, Leq, Sp, k, Sp, Leq, Sp, bound, Sp, Land, Sp, Call("Injective", t)),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, j, Sp, InMacro, Sp, atom, Comma, Sp,
                time, Sp, Gt, Sp, D(0), Sp, Land, Sp, weight, Sp, Gt, Sp, D(0), Close,
                Sp, Land, Sp, sum, Sp, weight, Sp, Eq, Sp, D(1)),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, r, Comma, Sp, s, Sp, InMacro, Sp, left, Comma, Sp,
                c, Comma, Sp, d, Sp, InMacro, Sp, right, Comma),
            Seq(Qquad, Sp, sum, Sp, weight, Sp, GapCosine(n, r, s, time), Sp, GapCosine(m, c, d, time),
                Sp, Eq, Sp, target, Close),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, u, Comma, Sp, v, Sp, InMacro, Sp, vertices, Comma, Sp,
                sum, Sp, weight, Sp, probability, Sp, Eq, Sp, new Formula.Fraction(D(1), Multiply(n, m)), Close)]);
    }

    private static Formula At(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Apply(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);

    private static Formula QuarterSquare(Formula size) =>
        new Formula.Floor(new Formula.Fraction(new Formula.Power(size, D(2)), D(4)));

    private static Formula GapCosine(Formula size, Formula first, Formula second, Formula time)
    {
        Formula eigenvalue = At(LambdaLower, size);
        Formula gap = Subtract(Apply(eigenvalue, first), Apply(eigenvalue, second));
        return Call("cos", Seq(Open, gap, Close, Sp, time));
    }
}
