using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class DiskTriangleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Area of a triangle clipped by a disk.",
        H("Area of a triangle clipped by a disk"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("volume-under-graph"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_underGraph"),
                H("Area from interval sections"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("a"), F.Le, F.Sp, F.Id("b"), F.Comma, F.Id("Continuous"),
                    F.Open, F.Id("f"), F.Close, F.Comma, F.Open, F.Forall, F.Sp,
                    F.Id("x"), F.InMacro, F.Sp, F.Id("Icc"), F.Open, F.Id("a"),
                    F.Comma, F.Id("b"), F.Close, F.Comma, F.Id("f"), F.Open,
                    F.Id("x"), F.Close, F.Ge, F.D(0), F.Close, F.Implies, F.Sp,
                    F.Id("V"), F.Open, F.Id("G"), F.Open, F.Id("a"), F.Comma,
                    F.Id("b"), F.Comma, F.Id("f"), F.Close, F.Close, F.Eq,
                    F.Id("ofReal"), F.Open, F.Id("integral"), F.Open, F.Id("a"),
                    F.Comma, F.Id("b"), F.Comma, F.Id("f"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fubini integrates the Lebesgue length of each vertical interval. The height is continuous on ℝ and nonnegative on the closed base interval Icc(a,b). The measure V uses extended nonnegative reals, and ofReal is the map ENNReal.ofReal from the real interval integral."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("volume-triangle"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle"),
                H("Area of the triangle"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("a"), F.Le, F.Sp, F.Id("b"), F.Comma, F.Id("s"), F.Ge,
                    F.D(0), F.Implies, F.Sp, F.Id("V"), F.Open, F.Id("T"), F.Open,
                    F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("s"), F.Close,
                    F.Close, F.Eq, F.Id("s"), F.Open, F.Id("b"), F.Minus,
                    F.Id("a"), F.Close, F.Caret, F.D(2), F.Slash, F.D(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integrating the linear height gives half the product of its base and its height."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-arc"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.integral_arc"),
                H("The circular primitive"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("a"), F.Le, F.Sp, F.Id("b"), F.Le, F.Sp,
                    F.Id("R"), F.Implies, F.Sp, F.Id("integral"), F.Open, F.Id("a"), F.Comma,
                    F.Id("b"), F.Comma, F.Id("arc"), F.Close, F.Eq, F.Id("J"),
                    F.Open, F.Id("b"), F.Close, F.Minus, F.Id("J"), F.Open,
                    F.Id("a"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Differentiate the square-root and arcsine terms inside the radius interval. Continuity at the endpoints permits the closed-interval integral."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triangle-disk"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle_inter_disk"),
                H("Disk intersection area"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("a"), F.Lt, F.Id("R"), F.Comma,
                    F.Id("a"), F.Lt, F.Id("b"), F.Comma, F.D(0), F.Lt,
                    F.Id("s"), F.Comma, F.Id("R"), F.Caret, F.D(2), F.Lt,
                    F.Id("b"), F.Caret, F.D(2), F.Plus, F.Open, F.Id("s"),
                    F.Open, F.Id("b"), F.Minus, F.Id("a"), F.Close, F.Close,
                    F.Caret, F.D(2), F.Implies, F.Sp, F.Id("area"), F.Eq, F.Id("s"),
                    F.Open, F.Id("k"), F.Minus, F.Id("a"), F.Close, F.Caret,
                    F.D(2), F.Slash, F.D(2), F.Plus, F.Id("J"), F.Open,
                    F.Id("min"), F.Open, F.Id("b"), F.Comma, F.Id("R"), F.Close,
                    F.Close, F.Minus, F.Id("J"), F.Open, F.Id("k"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here T is the triangle with slope s, k is the abscissa of the line and circle crossing, and J is the circular primitive. When the radius lies between the two support endpoints, the section height follows the sloped side until the unique crossing and then follows the circular arc."))),
                DescribeRole.Theorem))));
}
