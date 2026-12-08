using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class EndpointsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp endpoint limits of the violation fraction.",
        H("Sharp endpoint limits of the violation fraction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quartic-bounds"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_small_bounds"),
                H("Two explicit wedge bounds"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Lt, F.Id("c"), F.Le, F.D(1), F.Slash,
                    F.D(8), F.Implies, F.D(3), F.Id("c"), F.Caret, F.D(4),
                    F.Slash, F.Open, F.D(4), F.Open, F.D(1), F.Minus,
                    F.Id("c"), F.Close, F.Caret, F.D(2), F.Close, F.Le, F.Sp,
                    F.Id("P"), F.Open, F.Id("c"), F.Close, F.Le, F.D(3),
                    F.Id("c"), F.Caret, F.D(4), F.Slash, F.Open, F.D(4),
                    F.Open, F.D(1), F.Minus, F.Id("c"), F.Close, F.Caret,
                    F.D(2), F.Open, F.D(1), F.Minus, F.Id("c"), F.Minus,
                    F.Id("c"), F.Caret, F.D(2), F.Close, F.Caret, F.D(2),
                    F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here P denotes the strict violation fraction and e equals one minus the left support endpoint A. For positive concurrence at most one eighth, the violating wedge is squeezed between two straight wedges. Their areas are quadratic in their widths, which are both of order the square of concurrence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quartic-limit"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_quartic_limit"),
                H("Quartic onset"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.To, F.D(0), F.Caret, F.Plus, F.Implies, F.Sp,
                    F.Id("P"), F.Open, F.Id("c"), F.Close, F.Slash, F.Id("c"),
                    F.Caret, F.D(4), F.To, F.D(3), F.Slash, F.D(4)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide both wedge bounds by the fourth power of concurrence and take the right limit at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("saturation-bounds"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.saturation_area_bounds"),
                H("Cubic error in the centroid wedge"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Le, F.Sp, F.Id("c"), F.Lt, F.D(1), F.Comma,
                    F.D(1), F.Le, F.Sp, F.Id("B"), F.Comma, F.D(0), F.Le, F.Sp,
                    F.Id("e"), F.Le, F.D(1), F.Slash, F.D(9), F.Implies,
                    F.D(3), F.Id("e"), F.Caret, F.D(2), F.Slash, F.D(2),
                    F.Minus, F.D(2, 7), F.Id("e"), F.Caret, F.D(3), F.Le,
                    F.Open, F.D(1), F.Minus, F.Id("P"), F.Open, F.Id("c"),
                    F.Close, F.Close, F.Open, F.D(1), F.Minus, F.Id("c"),
                    F.Close, F.Caret, F.D(2), F.Slash, F.D(1, 2), F.Le,
                    F.D(3), F.Id("e"), F.Caret, F.D(2), F.Slash, F.D(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Truncate the straight wedge by a width quadratic in the gap from the lower support endpoint. The truncated wedge fits inside the disk and the removed area is at most cubic in that gap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("saturation-limit"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_saturation_limit"),
                H("Quadratic approach to saturation"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.To, F.Sp, F.Id("cstar"), F.Caret, F.Minus, F.Implies,
                    F.Open, F.D(1), F.Minus, F.Id("P"), F.Open, F.Id("c"),
                    F.Close, F.Close, F.Slash, F.Open, F.Id("cstar"), F.Minus,
                    F.Id("c"), F.Close, F.Caret, F.D(2), F.To, F.D(1, 6),
                    F.Slash, F.Open, F.D(1), F.Minus, F.Id("cstar"), F.Close,
                    F.Caret, F.D(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The gap from the lower support endpoint is linear in the concurrence deficit. Normalize the remaining area and divide by the squared deficit to obtain the left limit."))),
                DescribeRole.Theorem))));
}
