using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TwoCellCarrierDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, Formula argument) => Seq(Op(name), Open, argument, Close);

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Quaternions { get; } = Seq(Mathbb, Grp(F.Id("H")));

    private static Formula Unit { get; } = Call("unitary", Quaternions);

    private static Formula Space { get; } = Seq(Unit, Sp, Times, Sp, Unit);

    private static Formula Map { get; } = F.Id("A");

    private static Formula E { get; } = F.Id("e");

    private static Formula P { get; } = F.Id("p");

    private static Formula Q { get; } = F.Id("q");

    private static Formula V { get; } = F.Id("v");

    private static Formula X { get; } = F.Id("x");

    private static Formula Y { get; } = F.Id("y");

    private static Formula Inverse(Formula value) => Superscript(value, Seq(Minus, D(1)));

    private static Formula Conjugate(Formula value) => Seq(Overline, Grp(value));

    private static Formula Reading { get; } = Seq(Subscript(Kappa, D(1)), Pair(X, Y));

    private static Formula Class(Formula value) => Seq(OpenBracket, value, CloseBracket);

    private static Formula Matrix(Formula value) => Seq(E, Open, Class(value), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The linear isometries of the quaternions are the maps v -> p v q^(-1), of determinant one, and "
        + "v -> p conj(v) q^(-1), of determinant -1, with unit quaternions p and q; "
        + "pairs of unit quaternions, identified when their joint reading at weight one is one, form the "
        + "group SO(4).",
        H("The configurations of two quaternion cells up to a common sign"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-cell-carrier-rotations"),
                DeclarationHandle.Create(Prefix + "det_eq_one_iff_exists_mul_mul_inv"),
                H("Rotations of the quaternions"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Map, Sp, InMacro, Sp, Call("O", Quaternions), Comma, Esc,
                    Call("det", Map), Sp, Eq, Sp, D(1), Sp, Iff, Sp,
                    Exists, Sp, P, Comma, Sp, Q, Sp, InMacro, Sp, Unit, Comma, Esc,
                    Forall, Sp, V, Sp, InMacro, Sp, Quaternions, Comma, Esc,
                    Map, Open, V, Close, Sp, Eq, Sp, P, Sp, V, Sp, Inverse(Q)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here O(H) is the set of real-linear bijections of the quaternions H that preserve "
                        + "the norm, and det is the determinant of a real-linear map of the "
                        + "four-dimensional real space H. Such a map A has determinant one exactly when "
                        + "there are unit quaternions p and q with A(v) = p v q^(-1) for every quaternion v.")),
                    Paragraph(Text(
                        "For a unit quaternion u the reflection in the orthogonal complement of u is "
                        + "w -> -u conj(w) u, and it has determinant -1. Composing it with w -> p w q gives "
                        + "a map w -> p' conj(w) q', and composing it with w -> p conj(w) q gives a map "
                        + "w -> p' w q', again with unit quaternions p' and q'. By induction, a product of "
                        + "an even number of reflections has determinant one and is of the form "
                        + "w -> p w q, and a product of an odd number has determinant -1 and is of the form "
                        + "w -> p conj(w) q. By the theorem of Cartan and Dieudonne every element of O(H) "
                        + "is a product of reflections. If its determinant is one, it is of the first form, "
                        + "and the inverse of the right-hand factor is the q of the statement.")),
                    Paragraph(Text(
                        "Conversely, every unit quaternion is the square of a unit quaternion. With "
                        + "p = r^2 and q = s^2 the map v -> p v q^(-1) is the map v -> r v s^(-1) applied "
                        + "twice. The determinant of the latter is 1 or -1, so the determinant of its "
                        + "square is one.")),
                    Paragraph(Text(
                        "The second form belongs to determinant -1, as the next theorem states. The "
                        + "determinant of an element of O(H) is 1 or -1, so the two theorems together "
                        + "describe all of O(H)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-carrier-orientation-reversing"),
                DeclarationHandle.Create(Prefix + "det_eq_neg_one_iff_exists_mul_star_mul_inv"),
                H("Isometries of the quaternions of determinant minus one"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Map, Sp, InMacro, Sp, Call("O", Quaternions), Comma, Esc,
                    Call("det", Map), Sp, Eq, Sp, Minus, D(1), Sp, Iff, Sp,
                    Exists, Sp, P, Comma, Sp, Q, Sp, InMacro, Sp, Unit, Comma, Esc,
                    Forall, Sp, V, Sp, InMacro, Sp, Quaternions, Comma, Esc,
                    Map, Open, V, Close, Sp, Eq, Sp, P, Sp, Conjugate(V), Sp, Inverse(Q)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The bar is quaternion conjugation. An element A of O(H) has determinant -1 exactly "
                        + "when there are unit quaternions p and q with A(v) = p conj(v) q^(-1) for every "
                        + "quaternion v. For p = q = 1 this is conjugation itself.")),
                    Paragraph(Text(
                        "By the case analysis in the proof of the previous theorem, every element of O(H) "
                        + "either has determinant one and is of the form w -> p w q, or has determinant -1 "
                        + "and is of the form w -> p conj(w) q. This gives p and q when the determinant is "
                        + "-1. Conversely, let A(v) = p conj(v) q^(-1). The reflection in the orthogonal "
                        + "complement of 1 is w -> -conj(w) and has determinant -1. Applying first this "
                        + "reflection and then A gives v -> (-p) v q^(-1), which has determinant one by "
                        + "the previous theorem. Hence A has determinant -1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cell-carrier-congruence"),
                DeclarationHandle.Create(Prefix + "readingOneCon"),
                H("Identification of configurations of reading one"),
                StatementSource.FromAuthor(Disp(Seq(
                    X, Sp, Sim, Sp, Y, Sp, Iff, Sp, Reading, Sp, Eq, Sp, D(1), Comma, Quad, Sp,
                    X, Comma, Sp, Y, Sp, InMacro, Sp, Space))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A configuration is a pair x = (x_1, x_2) of unit quaternions, and configurations are "
                    + "multiplied cell by cell. The joint reading at weight one is "
                    + "kappa_1(x, y) = (1 + inner(x_1, y_1) inner(x_2, y_2))/2. Two configurations are "
                    + "identified when their reading is one, which happens exactly when y = x or "
                    + "y = (-x_1, -x_2). This is an equivalence relation, and it is compatible with the "
                    + "product: if x ~ y and x' ~ y', then x x' ~ y y'. Hence the classes form a group."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-cell-carrier-special-orthogonal-group"),
                DeclarationHandle.Create(Prefix + "exists_mulEquiv_specialOrthogonalGroup"),
                H("The classes form the group SO(4)"),
                StatementSource.FromAuthor(Disp(Seq(
                    Exists, Sp, E, Sp, InMacro, Sp, Op("Iso"),
                    Pair(Seq(Open, Space, Close, Slash, Sim), Call("SO", D(4))), Comma, Esc,
                    Open, Forall, Sp, X, Sp, InMacro, Sp, Space, Comma, Esc,
                    Forall, Sp, V, Sp, InMacro, Sp, Quaternions, Comma, Esc,
                    Matrix(X), Sp, Call("coord", V), Sp, Eq, Sp,
                    Call("coord", Seq(
                        Subscript(X, D(1)), Sp, V, Sp,
                        Subsuperscript(X, D(2), Seq(Minus, D(1))))), Close, Sp, Land, Esc,
                    Open, Forall, Sp, X, Comma, Sp, Y, Sp, InMacro, Sp, Space, Comma, Esc,
                    Reading, Sp, Eq, Sp, Fraction(D(1), D(2)), Open, D(1), Sp, Plus, Sp,
                    Fraction(D(1), D(4)), Call("tr", Seq(
                        Superscript(Matrix(X), F.Id("T")), Sp, Matrix(Y))), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Iso stands for the group isomorphisms, SO(4) is the group of real orthogonal "
                        + "matrices of size four with determinant one, [x] is the class of x, and coord(v) "
                        + "is the column of the four components of v in the basis 1, i, j, k. There is a "
                        + "group isomorphism e from the group of classes onto SO(4) such that e([x]) is the "
                        + "matrix of the map v -> x_1 v x_2^(-1). The second cell acts by its inverse, so "
                        + "that the action respects the product of configurations. The first condition "
                        + "determines e.")),
                    Paragraph(Text(
                        "In this picture the reading is a trace: for the matrices X and Y of the classes of "
                        + "x and y it is (1 + tr(X^T Y)/4)/2.")),
                    Paragraph(Text(
                        "Sending x to the matrix of v -> x_1 v x_2^(-1) is a homomorphism into SO(4), and by "
                        + "the first theorem it is onto. The trace of v -> p v q^(-1) is four times the "
                        + "product of the real parts of p and q. The matrix X^T Y belongs to x^(-1) y, and the "
                        + "real part of x_a^(-1) y_a is inner(x_a, y_a); this gives the formula for the "
                        + "reading. If two configurations have the same matrix, the formula shows that their "
                        + "reading equals the reading of a configuration with itself, which is one. If their "
                        + "reading is one, they differ by a common sign, which cancels in x_1 v x_2^(-1). So "
                        + "the homomorphism identifies exactly the configurations of reading one, and the "
                        + "isomorphism follows.")),
                    Paragraph(Text(
                        "Changing the sign of one cell only is not such an identification. The configuration "
                        + "(1, -1) acts by v -> -v, which has determinant one in dimension four, and its "
                        + "reading against (1, 1) is zero. The module does not state this example as a "
                        + "theorem. The determinant is the case p = 1, q = -1 of the first theorem, and the "
                        + "zero is the value of the joint reading after a flip of the second cell."))),
                DescribeRole.Theorem))));

    private static Formula Subsuperscript(Formula value, Formula lower, Formula upper) =>
        Seq(value, Underscore, Grp(lower), Caret, Grp(upper));
}
