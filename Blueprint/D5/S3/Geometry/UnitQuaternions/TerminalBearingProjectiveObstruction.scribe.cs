using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class TerminalBearingProjectiveObstructionDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two signed native gate routes through the same projective samples give different terminal line readings.",
        H("Projective samples do not determine the terminal tangent line reading"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + "claim"),
                H("Determinacy from projective samples, signed endpoints and Gram determinant"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("C"), Colon, Sp,
                    Forall, Sp, F.Id("x"), Comma, Sp, F.Id("r"), Comma, Sp, F.Id("s"), Comma, Sp,
                    Call("SharedData", F.Id("x"), F.Id("r"), F.Id("s")), Sp, Rightarrow, Sp,
                    Seq(Call("A", F.Id("x"), F.Id("r")), Caret, Grp(D(2))), Sp, Eq, Sp,
                    Seq(Call("A", F.Id("x"), F.Id("s")), Caret, Grp(D(2)))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The starting lift x is a rational quaternion. Each schedule r or s is an "
                        + "ordered pair of native gate addresses from 0 through 63. The first gate "
                        + "applies to x and the second applies to its signed output. With left "
                        + "and right scalar-positive units a and b, a gate acts by q ↦ a q conjugate(b).")),
                    Paragraph(Text(
                        "SharedData requires both traces to consist of unit lifts with orthogonal "
                        + "endpoints and both leg dots strictly above −1. The signed final lifts "
                        + "are equal, and the middle lifts agree up to sign. The latter is "
                        + "equality of their unoriented projective lines for unit lifts. The two "
                        + "three-lift Gram determinants are equal and strictly positive.")),
                    Paragraph(Text(
                        "A compares the direct and two-leg terminal tangents by their dot product, "
                        + "using the final lift as the initial tangent to both paths. The transports "
                        + "use F(a,b,u) = u − ((u·b)/(1 + a·b))(a + b) on the specified signed lifts. "
                        + "For a trace x → m → y, A is the dot of F(x,y,y) and F(m,y,F(x,m,y)). "
                        + "Squaring the dot product gives the line reading. "
                        + "[Transport formula](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7403976185)"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Opposite middle lifts give different squared comparisons"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("C")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take x = 1, y = j and m = (−1, 1, −1, 1)/2, with the real coordinate first. "
                        + "Addresses (21, 52) send 1 to m and then to +j. Addresses (59, 41) send "
                        + "1 to −m and then to +j. In the address 8ℓ + r, ℓ indexes the left rotor "
                        + "and r the right rotor. The four rotor-index pairs are (2, 5), (6, 4), "
                        + "(7, 3) and (5, 1). Each factor list puts the positive sign first and "
                        + "varies the last sign fastest. "
                        + "[Signed routes](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7404025436)")),
                    Paragraph(Text(
                        "The two leg dots are (−1/2, −1/2) on the first trace and (1/2, 1/2) on the "
                        + "second. Both have squared overlaps (1/4, 1/4, 0), in the order first leg, "
                        + "second leg, endpoints. Their Gram determinants are 1 − (1/2)² − (1/2)² = 1/2.")),
                    Paragraph(Text(
                        "With launch tangent j, the direct terminal vector is (−1, 0, 0, 0). The "
                        + "intermediate tangents are (1/2, 1/2, 1/2, 1/2) through m and "
                        + "(−1/2, 1/6, 5/6, 1/6) through −m. The respective terminal tangents are "
                        + "(1, 0, 0, 0) and (−7/9, 4/9, 0, 4/9). Their direct comparisons "
                        + "are −1 and 7/9, so the squared readings are 1 and 49/81.")),
                    Paragraph(Text(
                        "The short arc on the round sphere is chosen for each pair of signed lifts. "
                        + "Projecting the samples identifies m with −m while the chosen arcs still "
                        + "depend on these lifts. The result concerns the explicit rational "
                        + "transport on two-gate traces."))),
                DescribeRole.Theorem))));
}
