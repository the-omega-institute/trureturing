using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianUniformMixingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.";
    private const string GridTheoremGid =
        "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.powerTwo_primeSquare_native_uniform_mixing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common positive-time law gives all ordered product cosine moments and uniform average mixing on the native grid.",
        H("Uniform average mixing on Cartesian path grids"),
        Blocks(
            Describe.Lean(DescribeId.Create("cartesian-path-adjacency"),
                DeclarationHandle.Create(Prefix + "cartesianPathAdjacency"),
                H("Native Cartesian adjacency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the vertex pairs of P_N and P_M, the complex adjacency matrix is A_N ⊗ I_M + I_N ⊗ A_M."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("uniform-cartesian-average-of-product-moments"),
                DeclarationHandle.Create(Prefix + "uniform_cartesian_average_of_product_moments"),
                H("Uniform mixing from the product moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.exp_kronecker_sum"), Text(" factors the common-time propagator into the tensor product of its path propagators. Taking squared moduli gives the product of the two entry probabilities at that time, as in Kang’s Cartesian-product theorem. [Kang, Theorem S26](https://arxiv.org/html/2609.14463v1#Thmtheorem26)")),
                    Paragraph(Text("Expand each path entry probability in its eigenprojectors and cosine gaps. If all ordered product moments equal the products of the prescribed path moments, the weighted double expansion factors into the two single-path target sums. These sums are 1/N and 1/M by the path projector identities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("power-two-prime-square-native-uniform-mixing"),
                DeclarationHandle.Create(GridTheoremGid),
                H("The power-of-two by odd prime-square family"),
                StatementSource.FromAuthor(Disp(GridLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a ≥ 2 and p an odd prime, let N = 2^a−1 and M = p²−1. The same law on distinct strictly positive times gives both identities. The ordered mode pairs include coincident indices. For a path of size K, r in Fin K has zero-based index val(r), one-based mode label val(r)+1, and eigenvalue λ_K(r) = 2 cos(π(val(r)+1)/(K+1)). The target T_K is one on the diagonal, −1/K for distinct modes whose zero-based indices have the same parity, and zero for opposite parities. Comparing the one-based labels gives the same parity match. The matrix A is the native Cartesian adjacency cartesianPathAdjacency(N, M), and the last line takes the squared complex modulus of each vertex-pair entry.")),
                    Paragraph(Text("This infinite family answers Viren’s fourth question in §7, which asks which other graph families admit uniform average mixing. [Viren, §7, fourth question](https://arxiv.org/html/2612.12347v1#S7.p3.1)")),
                    Paragraph(Text("In Lean the declaration in this module is D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit.powerTwo_primeSquare_native_uniform_mixing.")),
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit"), Text(" supplies density in the product of the left full torus and the right folded torus. The left stretched law uses Kang’s sampled ramp. The right uses the block-constrained finite stretched law at p². Mixing each with its zero-mean Haar law gives full-support marginal probabilities. Their product barycenter transfers to the common positive-time orbit. The joint family follows from this common-orbit construction.")),
                    Paragraph(Text("On the left, write N = 2h+1. Swapping the two labels and simultaneously reflecting them preserve the gap cosine and its target. The strictly ordered off-diagonal pairs on or below the reflection diagonal have h(h+1) representatives. On the right, signed even modes encode differences in the upper triangle and sums in the lower triangle including the diagonal, using (M/2)² coordinates. Unit diagonal moments restore the cases of coincident mode labels. The product bound follows from these two counts.")),
                    Paragraph(Text("For P₇ × P₈, the right modulus is 9. There are 12 left and 16 right coordinates, giving a bound of 221 times. The cosine gaps between one-based modes 1 and 3 on each path have targets −1/7 and −1/8. Their cross moment is exactly 1/56, also the average of every native entry."))),
                DescribeRole.Theorem))));

    private static Formula GridLaw()
    {
        Formula a = F.Id("a"), p = F.Id("p"), n = F.Id("N"), m = F.Id("M");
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
            Seq(a, Comma, Sp, p, Sp, InMacro, Sp, naturals, Comma, Quad, Sp,
                D(2), Sp, Leq, Sp, a, Sp, Land, Sp, Call("Prime", p), Sp, Land, Sp, Call("Odd", p)),
            Seq(n, Sp, Eq, Sp, new Formula.Power(D(2), a), Sp, Minus, Sp, D(1), Comma, Quad, Sp,
                m, Sp, Eq, Sp, new Formula.Power(p, D(2)), Sp, Minus, Sp, D(1)),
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
