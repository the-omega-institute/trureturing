using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Repulsion;

internal sealed class AffineEnvelopeDocument : IScribeDocumentDefinition
{
    private static Formula Id(string s) => F.Id(s);
    private static Formula Norm(Formula x) => Seq(Vert, Sp, x, Vert);
    private static Formula Square(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Half => Seq(Frac, Grp(D(1)), Grp(D(2)));
    private static Formula Affine(Formula y) => Seq(Id("u"), Plus, y, Id("b"));
    private static Formula Statement => Seq(
        Forall, Sp, Id("E"), Colon, Sp, Id("Type"), Comma, Sp,
        OpenBracket, Id("NormedAddCommGroup"), Sp, Id("E"), CloseBracket, Sp,
        OpenBracket, Id("InnerProductSpace"), Sp, Seq(Mathbb, Grp(Id("R"))), Sp, Id("E"), CloseBracket,
        Comma, Sp, Forall, Sp, Id("u"), Comma, Sp, Id("b"), InMacro, Sp, Id("E"), Comma, Sp,
        Square(Norm(Seq(Id("u"), Minus, Half, Id("b")))), Plus,
        Square(Norm(Affine(Half))), Plus, D(2), Norm(Id("b")),
        Int, Underscore, Grp(Minus, Half), Caret, Grp(Half), Sp,
        Norm(Affine(Id("y"))), Sp, Id("dy"), Le, Sp,
        Open, D(1,2), Plus, Frac, Grp(D(1)), Grp(D(1,8,0,0)), Close,
        Open, Square(Norm(Id("u"))), Plus, Frac,
        Grp(Square(Norm(Id("b")))), Grp(D(1,2)), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common positive weight controls affine endpoint and derivative energy in every real inner product space.",
        H("Joint Affine Envelope Energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-envelope-energy-bound"),
                DeclarationHandle.Create("D5/S3/Zeros/Repulsion/AffineEnvelope.affine_envelope_le"),
                H("A dimension-independent bound for the same two vectors"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The vectors u and b belong to one real inner product space E; completeness "
                        + "is not required. The integral uses Lebesgue measure. Its affine path is "
                        + "u+y*b, centered on the interval [-1/2,1/2]. The right side uses the "
                        + "diagonal energy |u|^2+|b|^2/12 of this same path.")),
                    Paragraph(Text(
                        "For d>0 choose w(y)=sqrt(y^2+d+d^2), which is positive everywhere. "
                        + "Writing A=|u|^2, B=|b|^2 and c=<u,b>, the function "
                        + "A*log(y+w(y))+(B*y+2*c)*w(y) has derivative "
                        + "|u+y*b|^2/w(y)+B*w(y). The square "
                        + "(|u+y*b|-|b|*w(y))^2 is nonnegative, so this derivative "
                        + "dominates 2*|b|*|u+y*b|.")),
                    Paragraph(Text(
                        "At both endpoints w=1/2+d, and the two logarithm arguments are d "
                        + "and 1+d. The mixed endpoint terms cancel. Integrating the derivative "
                        + "therefore bounds the integral contribution by log((1+d)/d)*A+(1/2+d)*B. "
                        + "Set d=1/21600. The exponential-series bound exp(2)>=155/21 implies "
                        + "exp(10)>21601 and hence log(21601)<10. Adding the endpoint squares "
                        + "gives the displayed estimate.")),
                    Paragraph(Text(
                        "No division by a vector norm or by the diagonal energy occurs. The bound "
                        + "covers zero vectors and zero-dimensional spaces. It supplies the envelope "
                        + "energy step for confluent Gram estimates; it establishes no zero-spacing "
                        + "or simplicity assertion for the Riemann zeta function."))),
                DescribeRole.Theorem))));
}
