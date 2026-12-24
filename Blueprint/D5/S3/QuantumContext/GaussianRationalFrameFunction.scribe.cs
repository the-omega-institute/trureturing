using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumContext;

internal sealed class GaussianRationalFrameFunctionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumContext/GaussianRationalFrameFunction.";

    private static DocumentBlock.Describe Entry(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit assignment of the weights zero, one third and two thirds to the rays of the cube of the Gaussian rationals that sums to one on every orthogonal triple and is not a quadratic form.",
        H("A frame function on Gaussian rational rays that is not a quadratic form"),
        Blocks(
            Paragraph(Text(
                "The scalars are the numbers p + qi with p and q rational. The inner product of u and v is the sum of the products of the "
                + "conjugate of u_k with v_k, and N(v) is the inner product of v with itself.")),
            Entry("gaussian-rational-field", "GaussianRational", "Gaussian rationals",
                "K is the field of the numbers p + qi with p and q rational. Its star operation is complex conjugation."),
            Entry("gaussian-rational-unit-multiple", "HasUnitMultiple", "Multiples congruent to the all-ones vector",
                "The property U_r(v) says that some nonzero multiple of v has Gaussian integer coordinates, all congruent to 1 modulo 3, and a "
                + "squared norm congruent to r modulo 9. The coordinates are written as (1 + 3a_k) + 3b_k i with integers a_k and b_k."),
            Entry("gaussian-rational-ray-weight", "rayWeight", "Weight of a ray",
                "f(v) is 2/3 if U_3(v) holds, 0 if U_3(v) fails and U_6(v) holds, and 1/3 otherwise."),
            Describe.Lean(
                DescribeId.Create("gaussian-rational-frame-function-not-quadratic"),
                DeclarationHandle.Create(Prefix + "rayWeight_frame_function_not_quadratic"),
                H("A frame function that no matrix represents"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The first three lines say that f takes only the values 0, 1/3 and 2/3, is constant on rays, and sums to 1 "
                        + "on every triple of pairwise orthogonal nonzero vectors. The last line says that no complex three by three matrix gives the "
                        + "values of f even on the seven nonzero vectors whose coordinates are 0 and 1. The matrix is not assumed to be Hermitian. A matrix that gave "
                        + "the values of f on all nonzero rational vectors would give them on these seven. Hence neither f nor its restriction "
                        + "to the rational vectors comes from a matrix.")),
                    Paragraph(Text(
                        "The weight can also be described by a rule that uses a Gaussian integer multiple w of v whose coordinates are not all divisible by 3. If w is congruent to "
                        + "λ(1, 1, 1) modulo 3, compare N(w)/3 modulo 3 with the squared modulus of λ. The weight is 2/3 if they are equal, 0 if they are opposite, and 1/3 "
                        + "in all other cases. Multiplying w by an inverse of λ modulo 3 gives the rule used here. The agreement of the two rules is shown by this short "
                        + "calculation and is not a theorem of the module. The squared modulus of λ cannot be dropped: "
                        + "multiplication by 1 + i doubles the squared norm, so a rule that looks at the norm alone is not constant on rays.")),
                    Paragraph(Text(
                        "Call w normalised if its coordinates are congruent to 1 modulo 3. Its squared norm is 3 + 6t modulo 9, where t is the sum of the "
                        + "a_k. If two multiples of the same vector are normalised, clearing denominators in their ratio and reducing modulo 3 shows that they "
                        + "have the same t modulo 3. So U_3 and U_6 exclude each other. If two orthogonal vectors w and w' are both "
                        + "normalised, their inner product gives 1 + t + t' congruent to 0 modulo 3. Thus one squared norm is 3 modulo 9 exactly when the other is 6.")),
                    Paragraph(Text(
                        "Let u, v, w be pairwise orthogonal and let u have a normalised multiple. Take Gaussian integer multiples of v and w that are not zero "
                        + "modulo 3. Modulo 3 both lie in the orthogonal complement of (1, 1, 1). This is a plane containing (1, 1, 1) over the field of nine elements, "
                        + "and the Hermitian form on it has rank one with kernel spanned by (1, 1, 1). Since v and w are orthogonal, one of them is proportional to (1, 1, 1) "
                        + "modulo 3 and so has a normalised multiple.")),
                    Paragraph(Text(
                        "If u has weight 2/3 or 0, this other vector has the opposite weight 0 or 2/3. The third vector then has no normalised multiple, because "
                        + "the relation 1 + t + t' = 0 cannot hold for all three pairs when t is 0 or 2. Its weight is 1/3 and the sum is 1. If no vector of the "
                        + "triple has weight 2/3 or 0, the sum is three times 1/3. For example, (1, 1, 1), (1, 1, -2), (1, -1, 0) have the weights 2/3, 0, 1/3.")),
                    Paragraph(Text(
                        "A vector with a zero coordinate has no normalised multiple, so its weight is 1/3. If a matrix A represented f on the seven vectors, "
                        + "the values at e_j and e_j + e_k would give A_jj = 1/3 and A_jk + A_kj = 0. The value at (1, 1, 1) would then be 1/3, but it is 2/3.")),
                    Paragraph(Text(
                        "Over the real and the complex numbers in dimension three, Gleason proved that every nonnegative frame function is a quadratic form "
                        + "(Journal of Mathematics and Mechanics 6, 1957, 885-893). The theorem here shows that this fails when only the rays with coordinates in K are available. "
                        + "Godsil and Zaks (arXiv:1201.0486) show that the orthogonality graph of the unit vectors with rational coordinates in three dimensions is 3-colourable, and Meyer (arXiv:quant-ph/9905080) uses such colourings in connection with the Kochen-Specker theorem. These concern rational unit vectors in real three-space, not all rays over ℚ or K. "
                        + "The theorem here is not taken from these papers."))),
                DescribeRole.Theorem))));

    private static readonly Formula U = F.Id("u"), V = F.Id("v"), W = F.Id("w"), C = F.Id("c"), A = F.Id("A");

    private static Formula Weight(Formula v) => Seq(F.Id("f"), Open, v, Close);

    private static Formula Third(byte n) => Seq(Frac, Grp(D(n)), Grp(D(3)));

    private static Formula Cube(string field) => Seq(F.Id(field), Caret, Grp(D(3)));

    private static Formula NonzeroIn(Formula names, string field) => Seq(
        Forall, Sp, names, InMacro, Sp, Cube(field), Setminus, OpenBrace, D(0), CloseBrace);

    private static Formula Inner(Formula a, Formula b) => Seq(Langle, Sp, a, Comma, b, Rangle);

    private static Formula Adjoint => Seq(V, Caret, Grp(Star));

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(Amp, Forall, Sp, V, InMacro, Sp, Cube("K"), Comma, Quad, Sp, Weight(V), InMacro, Sp,
            OpenBrace, D(0), Comma, Third(1), Comma, Third(2), CloseBrace, Comma),
        Seq(Amp, Forall, Sp, C, InMacro, Sp, F.Id("K"), Setminus, OpenBrace, D(0), CloseBrace, Comma, Sp,
            Forall, Sp, V, InMacro, Sp, Cube("K"), Comma, Quad, Sp, Weight(Seq(C, V)), Eq, Weight(V), Comma),
        Seq(Amp, NonzeroIn(Seq(U, Comma, V, Comma, W), "K"), Comma, Quad, Sp,
            Inner(U, V), Eq, Inner(U, W), Eq, Inner(V, W), Eq, D(0), Sp, Rightarrow, Sp,
            Weight(U), Plus, Weight(V), Plus, Weight(W), Eq, D(1), Comma),
        Seq(Amp, Neg, Exists, Sp, A, InMacro, Sp, Seq(Mathbb, Grp(F.Id("C"))), Caret, Grp(Seq(D(3), Times, Sp, D(3))), Comma, Sp,
            Forall, Sp, V, InMacro, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Caret, Grp(D(3)),
            Setminus, OpenBrace, D(0), CloseBrace, Comma, Quad, Sp, Weight(V), Eq,
            Frac, Grp(Seq(Adjoint, A, V)), Grp(Seq(Adjoint, V)), Dot),
    ]));
}
