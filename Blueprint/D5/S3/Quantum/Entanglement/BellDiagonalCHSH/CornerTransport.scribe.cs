using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class CornerTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Area transport between Bell corners.",
        H("Area transport between Bell corners"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-slice"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_slice_iff"),
                H("The positive concurrence planes"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.Gt, F.D(0), F.Implies, F.Open, F.Id("physical"),
                    F.Land, F.Sp, F.Id("C"), F.Eq, F.Id("c"), F.Land, F.Sp, F.Id("p"),
                    F.Open, F.Id("j"), F.Close, F.Eq, F.Id("maxWeight"), F.Close,
                    F.Iff, F.Open, F.Id("x"), F.Ge, F.Sp, F.Id("c"), F.Land, F.Sp,
                    F.Id("y"), F.Ge, F.Sp, F.Id("c"), F.Land, F.Sp, F.Id("z"), F.Ge, F.Sp,
                    F.Id("c"), F.Land, F.Sp, F.Id("x"), F.Plus, F.Id("y"), F.Plus,
                    F.Id("z"), F.Eq, F.D(1), F.Plus, F.D(2), F.Id("c"),
                    F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("To reach corner j, multiply the unsigned triple (x, y, z) componentwise by sign(j), whose entries have product −1. Relative to the signed Φ⁺ reference (x, −y, z), this preserves all signs or flips a pair and permutes the Bell weights. At c = 1/2 the unsigned centroid (2/3, 2/3, 2/3) gives a negative Bell weight of −1/4 if used directly as a signed triple. Its signed Φ⁺ reference gives weights (3/4, 1/12, 1/12, 1/12)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intrinsic-distance"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.intrinsic_distance_sq"),
                H("Orthonormal coordinates"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Open, F.Id("X"), F.Open, F.Id("p"), F.Close, F.Minus,
                    F.Id("X"), F.Open, F.Id("q"), F.Close, F.Close, F.Caret,
                    F.D(2), F.Plus, F.Open, F.Id("Y"), F.Open, F.Id("p"),
                    F.Close, F.Minus, F.Id("Y"), F.Open, F.Id("q"), F.Close,
                    F.Close, F.Caret, F.D(2), F.Eq, F.Open, F.Id("x"),
                    F.Open, F.Id("p"), F.Close, F.Minus, F.Id("x"), F.Open,
                    F.Id("q"), F.Close, F.Close, F.Caret, F.D(2), F.Plus,
                    F.Open, F.Id("y"), F.Open, F.Id("p"), F.Close, F.Minus,
                    F.Id("y"), F.Open, F.Id("q"), F.Close, F.Close, F.Caret,
                    F.D(2), F.Plus, F.Open, F.Id("z"), F.Open, F.Id("p"),
                    F.Close, F.Minus, F.Id("z"), F.Open, F.Id("q"), F.Close,
                    F.Close, F.Caret, F.D(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared distance in these coordinates equals the squared Euclidean distance along the signed concurrence plane."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gram-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.volume_intrinsic"),
                H("The constant area factor"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("V"), F.Open, F.Id("intrinsic"), F.Open, F.Id("E"), F.Close,
                    F.Close, F.Eq, F.Sqrt, F.D(3), F.Id("V"), F.Open,
                    F.Id("E"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two orthonormal plane coordinates have Jacobian of absolute value square root of three relative to the first two unsigned correlations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-sublevel"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_sublevel_area"),
                H("Area preservation under paired sign changes"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("V"), F.Open, F.Id("signedSublevel"), F.Open, F.Id("j"), F.Comma,
                    F.Id("c"), F.Comma, F.Id("R"), F.Close, F.Close, F.Eq,
                    F.Id("V"), F.Open, F.Id("sublevel"), F.Open, F.Id("c"), F.Comma,
                    F.Id("R"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Changing the signs preserves both the squared score and the chart area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intrinsic-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.cdf_eq_intrinsic"),
                H("The Euclidean area ratio"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("F"), F.Open, F.Id("c"), F.Comma, F.Id("R"), F.Close,
                    F.Eq, F.Id("V"), F.Open, F.Id("intrinsic"), F.Open, F.Id("sublevel"),
                    F.Open, F.Id("c"), F.Comma, F.Id("R"), F.Close, F.Close,
                    F.Close, F.Slash, F.Id("V"), F.Open, F.Id("intrinsic"), F.Open,
                    F.Id("S"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant Gram factor cancels in the totalized area ratios. For 0 < c < 1 the denominator is positive and the ratio is the normalized sublevel probability."))),
                DescribeRole.Theorem))));
}
