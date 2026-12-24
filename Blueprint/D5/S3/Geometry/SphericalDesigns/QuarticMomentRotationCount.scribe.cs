using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.SphericalDesigns;

internal sealed class QuarticMomentRotationCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/SphericalDesigns/QuarticMomentRotationCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A quartic moment identity needs at least (n - 1)(n + 2)/2 directions, and positively weighted rotations that erase every quadrupole number at least nine.",
        H("Counting directions and rotations by quartic moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quartic-moment-direction-count"),
                DeclarationHandle.Create(Prefix + "quartic_moment_card"),
                H("Directions in a quartic moment identity"),
                StatementSource.FromAuthor(Directions()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here n and N are natural numbers, the index i runs over N values, and vectors have n real coordinates. "
                        + "For n = 0 there is no nonzero vector, so the hypotheses fail. "
                        + "The matrix B need not be symmetric, since only its quadratic form enters.")),
                    Paragraph(Text(
                        "Let A be a traceless symmetric matrix with (v_i, A v_i) = 0 for every i. Take an orthonormal basis u_j of eigenvectors "
                        + "of A with eigenvalues l_j, and put b_j = (u_j, B u_j). The identity at u_j gives the sum of w_i (v_i, u_j)^4 as b_j, so b_j is at least 0. "
                        + "Evaluating the identity at u_j + u_k and u_j - u_k gives, for distinct j and k, the sum of w_i (v_i, u_j)^2 (v_i, u_k)^2 as "
                        + "(b_j + b_k)/6.")),
                    Paragraph(Text(
                        "Every b_j is positive. If b_j = 0, then every v_i is orthogonal to u_j, so the mixed sums vanish and every b_k is zero. "
                        + "Then every v_i is orthogonal to the whole basis, which contradicts the hypothesis that some v_i is not zero.")),
                    Paragraph(Text(
                        "Expanding (v_i, A v_i) in the basis and using that the l_j add up to zero, the sum of w_i (v_i, A v_i)^2 equals 2/3 of the "
                        + "sum of l_j^2 b_j. The left side is zero, so every l_j is zero and A = 0. Hence a symmetric matrix is determined by its "
                        + "trace and the N numbers (v_i, A v_i). This gives n(n + 1)/2 at most N + 1, which is the stated bound.")),
                    Paragraph(Text(
                        "Some v_i must be nonzero, because N = 1, v_1 = 0 and B = 0 satisfy the identity in every dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nine-least-quadrupole-erasure"),
                DeclarationHandle.Create(Prefix + "nine_least_quadrupole_erasure"),
                H("Nine rotations are least for the quadrupole"),
                StatementSource.FromAuthor(Rotations()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here O(3) and SO(3) are the real orthogonal and special orthogonal groups. IsQuadrupole(Q) means that Q is a real "
                        + "symmetric 3 by 3 matrix of trace zero. The first clause allows improper transformations and arbitrary positive weights. The second clause "
                        + "attains the bound with proper rotations and equal weights.")),
                    Paragraph(Text(
                        "For the bound, replace R_i by det(R_i) R_i, which acts in the same way on matrices. Euler angles write it as the action of a unit "
                        + "quaternion q_i. For a quaternion x with rotation-scaling matrix T(x), the trace of the map induced by the transpose of T(x) times R_i on the traceless symmetric "
                        + "matrices is 16 t^4 - 12 t^2 |x|^2 + |x|^4 with t = (q_i, x). The weighted sum of these traces is zero, so the sum of "
                        + "w_i (q_i, x)^4 equals |x|^2 times a quadratic form in x. The first theorem with n = 4 gives 18 at most 2N.")),
                    Paragraph(Text(
                        "For the nine rotations, let a be a third turn about the third coordinate axis and b the cyclic permutation of the "
                        + "coordinates, and take the products a^j b^k with j and k from 0 to 2. Averaging a traceless symmetric Q over the powers "
                        + "of b leaves a multiple of the matrix with zeros on the diagonal and ones elsewhere. Averaging that matrix over the powers of a "
                        + "gives zero.")),
                    Paragraph(Text(
                        "The condition that N is positive excludes the empty sum. Positive weights are used in the proof, and nothing is claimed for "
                        + "signed weights."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/UnitQuaternions/SU2EulerCover"))]));

    private static Formula N => F.Id("N");
    private static Formula Index => F.Id("i");
    private static Formula X => F.Id("x");
    private static Formula Q => F.Id("Q");
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula At(string name) => new Formula.Subscript(F.Id(name), Index);
    private static Formula Pow(Formula x, Formula e) => Seq(x, Caret, Grp(e));
    private static Formula Dot(Formula a, Formula b) => Seq(Open, a, Cdot, Sp, b, Close);
    private static Formula SumTo(Formula n) =>
        Seq(Sum, Underscore, Grp(Seq(Index, Eq, D(1))), Caret, Grp(n));
    private static Formula Group(string name) => Seq(Operatorname, Grp(F.Id(name)), Open, D(3), Close);
    private static Formula Conjugate => Seq(At("R"), Q, Pow(At("R"), Seq(Operatorname, Grp(F.Id("T")))));
    private static Formula Quadrupole => Seq(Operatorname, Grp(F.Id("IsQuadrupole")), Open, Q, Close);
    private static Formula Positive => Seq(Open, Forall, Sp, Index, Comma, Sp, D(0), Lt, At("w"), Close);

    private static Formula Directions() => Disp(new Formula.Aligned([
        Seq(Amp, Positive, Sp, Land, Sp, Open, Exists, Sp, Index, Comma, Sp, At("v"), Neq, Sp, D(0), Close),
        Seq(Amp, Land, Sp, Open, Forall, Sp, X, InMacro, Pow(Real, F.Id("n")), Comma, Sp, SumTo(N), At("w"),
            Pow(Dot(At("v"), X), D(4)), Eq, Dot(X, X), Dot(X, Seq(F.Id("B"), X)), Close),
        Seq(Amp, Quad, Implies, Sp, Open, F.Id("n"), Minus, D(1), Close, Open, F.Id("n"), Plus, D(2), Close, Le, Sp, D(2), N),
    ]));

    private static Formula Rotations() => Disp(new Formula.Aligned([
        Seq(Amp, Open, Forall, Sp, N, Comma, Sp, D(0), Lt, N, Implies, Sp, Forall, Sp, F.Id("w"), InMacro, Pow(Real, N), Comma, Sp,
            Positive, Implies, Sp, Forall, Sp, F.Id("R"), InMacro, Pow(Group("O"), N), Comma),
        Seq(Amp, Quad, Sp, Open, Forall, Sp, Q, Comma, Sp, Quadrupole, Implies, Sp, SumTo(N), At("w"), Conjugate, Eq, D(0), Close,
            Implies, Sp, D(9), Le, Sp, N, Close),
        Seq(Amp, Land, Sp, Exists, Sp, F.Id("R"), InMacro, Pow(Group("SO"), D(9)), Comma, Sp, Forall, Sp, Q, Comma, Sp, Quadrupole, Implies, Sp,
            SumTo(D(9)), Conjugate, Eq, D(0)),
    ]));
}
