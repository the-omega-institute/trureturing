using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class BaseNormContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        Formula vectorSpace = F.Id("V");
        Formula cone = F.Id("C");
        Formula functional = F.Id("u");
        Formula dynamics = F.Id("T");
        Formula time = F.Id("t");
        Formula otherTime = F.Id("s");
        Formula vector = F.Id("x");
        Formula timedDynamics = Seq(
            dynamics, Underscore, Grp(time));
        Formula otherDynamics = Seq(
            dynamics, Underscore, Grp(otherTime));
        Formula mappedVector = Seq(timedDynamics, Open, vector, Close);
        Formula mappedCone = Seq(otherDynamics, Open, cone, Close);
        Formula composedFunctional = Seq(
            functional, Sp, Circ, Sp, otherDynamics);
        Formula statement = Disp(Seq(
            Forall, Sp, vectorSpace, Comma, Sp, cone, Comma, Sp,
            functional, Comma, Sp, dynamics, Comma, Sp,
            time, Comma, Sp, vector, Comma, RowBreak, Grp(),
            Call("ConvexCone", cone, vectorSpace), Sp, Land, Sp,
            Call("Generates", cone, vectorSpace), Sp, Land, Sp,
            Call("StrictlyPositive", functional, cone), Sp, Land,
            RowBreak, Grp(),
            Open, Forall, Sp, otherTime, Comma, Sp,
            mappedCone, Sp, Subseteq, Sp, cone, Sp, Land, Sp,
            composedFunctional, Sp, Eq, Sp, functional, Close,
            Sp, Rightarrow, Sp, RowBreak, Grp(),
            Call("baseNorm", cone, functional, mappedVector), Sp, Leq, Sp,
            Call("baseNorm", cone, functional, vector), Dot));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Positive normalization-preserving dynamics contract the cone base norm.",
            H("Base Norm Contraction"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("functional-nonneg-on-cone"),
                    DeclarationHandle.Create(
                        "D5/S3/Quantum/Dynamics/BaseNormContraction.functional_nonneg_on_cone"),
                    H("Strict positivity implies nonnegativity on the whole cone"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Sp, vectorSpace, Comma, Sp, cone, Comma, Sp,
                        functional, Comma, Sp, vector, Comma, RowBreak, Grp(),
                        Call("AddCommGroup", vectorSpace), Sp, Land, Sp,
                        Call("Module", Call("Real"), vectorSpace), Sp, Land, Sp,
                        Call("ConvexCone", cone, vectorSpace), Sp, Land, Sp,
                        Call("RealLinearFunctional", functional, vectorSpace), Sp, Land, Sp,
                        Call("StrictlyPositive", functional, cone), Sp, Land, Sp,
                        vector, Sp, InMacro, Sp, cone, Sp, Rightarrow, Sp,
                        D(0), Sp, Leq, Sp, Call("Eval", functional, vector), Dot))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "For any additive commutative group V with a real module structure, "
                            + "any real convex cone C and any real-linear functional u strictly "
                            + "positive on every nonzero element of C, u is nonnegative at every "
                            + "element of C, including zero. No norm, dimension, closedness or "
                            + "generating hypothesis is used. In cone_decomposition_costs_bddBelow, "
                            + "this nonnegativity bounds every cone-decomposition cost below by zero."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create(
                        "positive-normalization-preserving-dynamics-contract-base-norm"),
                    DeclarationHandle.Create(
                        "D5/S3/Quantum/Dynamics/BaseNormContraction."
                            + "positive_normalization_preserving_dynamics_contracts_base_norm"),
                    H("Positive normalized dynamics are base-norm contractions"),
                    StatementSource.FromAuthor(statement),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "Let V be a real vector space and C a convex cone that generates V "
                                + "by differences. A real-linear functional u is strictly "
                                + "positive on every nonzero cone element.")),
                        Paragraph(Text(
                            "The base norm is constructed as the infimum of u(a)+u(b) over all "
                                + "cone decompositions x=a-b. Thus the norm object is built from "
                                + "the source cone and functional rather than assumed as an "
                                + "unrelated ambient norm.")),
                        Paragraph(Text(
                            "For every time, the real-linear dynamics maps C into C and preserves "
                                + "u. Applying it to any decomposition of x produces a cone "
                                + "decomposition of the evolved vector with exactly the same "
                                + "cost.")),
                        Paragraph(Text(
                            "The decomposition-cost set for x is therefore contained in the one "
                                + "for its image. Reversed monotonicity of infima gives the stated "
                                + "contraction."))),
                    DescribeRole.Theorem),
                new DocumentBlock.Section(H("Three-label calibration for finite process distance"), Blocks(
                    Paragraph(Text(
                        "Let K be nonempty, compact and convex in a finite-dimensional real affine space. "
                        + "Suppose a distance satisfies the triangle "
                        + "inequality, dominates the outcome differences of all affine effects K→[0,1], "
                        + "and contracts total variation under preparation of up to three objects. "
                        + "Then it is the gauge of K−K on the affine directions. "
                        + "The polar of K−K gives the lower bound by shifting linear functionals with oscillation "
                        + "at most one to effects in [0,1].")),
                    Paragraph(Text(
                        "For x and y in the relative interior of K, write y−x=λ(v−w) at gauge λ by compactness. "
                        + "Subdivide the segment. "
                        + "For small a=λ/n, each step has preparations aw+(1−a)h and av+(1−a)h, "
                        + "with h in K by the uniform interior margin. Their classical distance is a. "
                        + "Summing gives the gauge upper bound. A binary mixture of each endpoint with an interior "
                        + "point moves the boundary case into this proof, with error at most the mixing weight.")),
                    Paragraph(Text(
                        "For a finite comb, admit the full strategy testers and random selection of three complete "
                        + "strategies. On differences with zero normalization, the base-norm unit ball is (K−K)/2. "
                        + "Gutoski's strategy-order unit ball agrees: a normalized S dominating ±Δ gives the "
                        + "positive components (S±Δ)/2 of mass 1/2, and a base-norm decomposition can be padded "
                        + "to a normalized S. This yields half the strategy norm, or half the diamond norm for one "
                        + "channel slot. Random selection of strategies is an explicit experimental premise.")),
                    Paragraph(Text(
                        "For quantum states in fixed dimension d≥3, three diagonal basis labels implement the "
                        + "reverse preparation by a d-to-d channel, so commuting-state consistency, same-dimension "
                        + "data processing and the triangle inequality determine trace distance. For d=2 use Bloch "
                        + "vectors and f(x)=(2−|x|²)x₁x₂/sqrt(3). Take the maximum of trace distance and the "
                        + "supremum of the absolute f gap over all qubit channels. Composition gives same-dimension "
                        + "data processing. The f gap is bounded by displacement divided by full chord length, "
                        + "so this metric agrees with classical variation on every commuting qubit pair.")),
                    Paragraph(Text(
                        "For u=|x|² and q the squared transverse component of a unit chord direction, the squared "
                        + "derivative times squared chord length is at most "
                        + "[16u(1−u)²+4u³((5−4u)q−(4−3u)q²)]/3. Maximizing the quadratic and clearing "
                        + "4−3u reduces the bound to positivity of −16u⁵+88u⁴−185u³+176u²−73u+12. "
                        + "Its degree-five Bernstein coefficients on the two halves of [0,1] are positive. "
                        + "At (3/4,0,0) and (3/4,1/8,0), the f gap is 273/(2048 sqrt(3))>1/16, "
                        + "the trace distance. Preparing these states from (0,−1,0), (0,1,0) and "
                        + "(4/5,1/15,0) costs total variation 1/16, so the metric fails ternary calibration. "
                        + "The proof and coefficient lists are recorded in request #1291.")))))));
    }
}
