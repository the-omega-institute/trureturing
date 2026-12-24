using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class BoundedHeightQuaternionNormDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Powers of a primitive integer quaternion acquire a common factor at the second power or never, and this gives the greatest norm of a product of quaternions of bounded height.",
        H("Integer quaternion products without a common factor"),
        Blocks(
            Paragraph(Text(
                "An integer quaternion q = w + x i + y j + z k is called primitive, written Prim(q), when the only common divisors of w, x, y and z are 1 and -1. "
                + "Its real part is Re(q) = w and its norm is N(q) = w² + x² + y² + z². The zero quaternion is not primitive.")),
            Describe.Lean(
                DescribeId.Create("quaternion-primitive-powers"),
                DeclarationHandle.Create(Module + "primitive_pow_iff"),
                H("When a power is primitive"),
                StatementSource.FromAuthor(Disp(Powers())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here gcd(2Re(q), N(q)) = 1 means that these two integers are coprime. For primitive q the following are therefore equivalent: every power of q is primitive; "
                        + "the square of q is primitive; 2Re(q) and N(q) are coprime. If they are not coprime, every power from the second on has a common factor.")),
                    Paragraph(Text(
                        "The proof uses q² = 2Re(q) q - N(q). It gives, by induction, that q^(n+1) and (2Re(q))^n q have coordinates congruent modulo every divisor of N(q). "
                        + "Let p be a prime dividing N(q). If p divides 2Re(q), then p divides every coordinate of q² and hence of all higher powers. "
                        + "If p does not divide 2Re(q) and divides every coordinate of a power, it divides every coordinate of q. "
                        + "A prime that does not divide N(q) cannot divide every coordinate of a power, since its square would divide N(q)^n.")),
                    Paragraph(Text(
                        "Primitivity alone does not suffice: the quaternion 1 + i is primitive, and its square is 2i. Here 2Re(q) = N(q) = 2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quaternion-bounded-height-greatest-norm"),
                DeclarationHandle.Create(Module + "isGreatest_normSq_reduced_product"),
                H("The greatest norm at bounded height"),
                StatementSource.FromAuthor(Disp(Greatest())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here e(M) is the quaternion M + M i + M j + (M - 1) k, and Step(M,s) says that s is primitive and that its four coordinates have absolute value at most M. "
                        + "The product of the s(i) is taken in the order i = 1, ..., n, and the empty product is 1. So the set consists of the norms of all primitive q that remain when the common factor c "
                        + "is removed from a product of n such steps.")),
                    Paragraph(Text(
                        "For the upper bound, if M divided all four coordinates of a step, the step would not be primitive, because M is at least 2. "
                        + "So one coordinate has absolute value at most M - 1, and the norm of the step is at most 3M² + (M - 1)² = 4M² - 2M + 1. "
                        + "Norms multiply, so c² N(q) is at most the n-th power of this number, and c is not zero because no step is zero.")),
                    Paragraph(Text(
                        "The bound is attained because e(M) loses nothing: twice its real part is 2M, its norm is 2M(2M - 1) + 1, and these are coprime. "
                        + "By the preceding theorem every power of e(M) is primitive, so its norm is not reduced.")),
                    Paragraph(Text(
                        "The hypothesis that M is at least 2 is needed: for M = 1 the quaternion 1 + i + j + k is a step of norm 4, while 4M² - 2M + 1 = 3."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Set(string name) => Seq(Mathbb, Grp(X(name)));
    private static Formula Quaternions => Seq(Set("H"), Open, Set("Z"), Close);
    private static Formula Fn(string name, Formula argument) => Seq(Operatorname, Grp(X(name)), Open, argument, Close);
    private static Formula Norm(Formula argument) => Seq(X("N"), Open, argument, Close);
    private static Formula Power(Formula body, string exponent) => Seq(body, Caret, Grp(X(exponent)));
    private static Formula Extremal => Seq(X("e"), Open, X("M"), Close);
    private static Formula StepNorm => Seq(Open, D(4), X("M"), Caret, Grp(D(2)), Minus, D(2), X("M"), Plus, D(1), Close);

    private static Formula Powers() => Seq(
        Forall, Sp, X("q"), InMacro, Sp, Quaternions, Comma, Sp, Forall, Sp, X("n"), InMacro, Sp, Set("N"), Comma, Sp,
        Open, Fn("Prim", Power(X("q"), "n")), Sp, Leftrightarrow, Sp,
        X("n"), Eq, D(0), Sp, Lor, Sp,
        Open, Fn("Prim", X("q")), Sp, Land, Sp,
        Open, X("n"), Eq, D(1), Sp, Lor, Sp,
        Fn("gcd", Seq(D(2), Fn("Re", X("q")), Comma, Norm(X("q")))), Eq, D(1), Close, Close, Close);

    private static Formula Greatest() => new Formula.Aligned([
        Seq(Forall, Sp, X("M"), InMacro, Sp, Set("Z"), Comma, Sp, D(2), Leq, Sp, X("M"), Sp, Rightarrow, Sp,
            Forall, Sp, X("n"), InMacro, Sp, Set("N"), Comma),
        Seq(Fn("Prim", Power(Extremal, "n")), Sp, Land, Sp, Norm(Power(Extremal, "n")), Eq, Power(StepNorm, "n"), Sp, Land),
        Seq(Power(StepNorm, "n"), Eq, Operatorname, Grp(X("max")), OpenBrace, Norm(X("q")), Mid, Sp,
            X("q"), InMacro, Sp, Quaternions, Comma, Sp, Fn("Prim", X("q")), Comma, Sp,
            Exists, Sp, X("c"), InMacro, Sp, Set("Z"), Comma, Sp,
            Exists, Sp, X("s"), Colon, OpenBrace, X("i"), InMacro, Sp, Set("N"), Mid, Sp, D(1), Leq, Sp, X("i"), Leq, Sp, X("n"), CloseBrace, To, Sp, Quaternions, Comma),
        Seq(Open, Forall, Sp, X("i"), Comma, Sp, Fn("Step", Seq(X("M"), Comma, X("s"), Open, X("i"), Close)), Close, Sp, Land, Sp,
            Prod, Underscore, Grp(Seq(X("i"), Eq, D(1))), Caret, Grp(X("n")), Sp, X("s"), Open, X("i"), Close, Eq, X("c"), Sp, X("q"), CloseBrace),
    ]);
}
