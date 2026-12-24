using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class TetrahedronTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict spin CHSH tail under uniform Bell-diagonal volume.",
        H("The Bell-diagonal CHSH volume tail"),
        Blocks(
            Paragraph(Text("Let T be the physical Bell-diagonal correlation tetrahedron in ℝ³, " +
                "defined by the nonnegativity of all four Bell weights. With three-dimensional " +
                "Lebesgue measure V, set F(b) = V({t ∈ T | scoreSq(t) > b²}) / V(T). " +
                "The squared score is the sum of the two largest squared correlation magnitudes, " +
                "so F(b) is the strict upper tail of half the optimized spin CHSH score for the " +
                "nonnegative thresholds below. " +
                "[Source statement](https://github.com/the-omega-institute/trureturing/issues/43696#issuecomment-7651806622)")),
            Describe.Lean(
                DescribeId.Create("exact-volume-tail"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_exact"),
                H("Integral and closed form on the closed threshold interval"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(1), F.Le, F.Sp, F.Id("b"), F.Le, F.Sqrt, F.Grp(F.D(2)), F.Implies, F.Sp,
                    F.Id("F"), F.Open, F.Id("b"), F.Close, F.Eq,
                    F.D(9), F.Int, F.Underscore, F.Grp(F.Seq(F.Id("b"), F.Slash, F.Sqrt, F.Grp(F.D(2)))),
                    F.Caret, F.Grp(F.D(1)), F.Sp,
                    F.Open, F.D(1), F.Minus, F.Id("x"), F.Close,
                    F.Open, F.Id("x"), F.Minus, F.Sqrt,
                    F.Grp(F.Seq(F.Id("b"), F.Caret, F.D(2), F.Minus, F.Id("x"), F.Caret, F.D(2))),
                    F.Close, F.Sp, F.Id("dx"), F.Eq,
                    F.Frac, F.Grp(F.D(3)), F.Grp(F.D(2)), F.Plus,
                    F.D(3), F.Id("b"), F.Caret, F.D(3), F.Slash, F.Sqrt, F.Grp(F.D(2)),
                    F.Minus, F.Frac, F.Grp(F.D(3)), F.Grp(F.D(2)),
                    F.Open, F.D(2), F.Id("b"), F.Caret, F.D(2), F.Plus, F.D(1),
                    F.Close, F.Sqrt, F.Grp(F.Seq(F.Id("b"), F.Caret, F.D(2), F.Minus, F.D(1))),
                    F.Minus, F.Frac, F.Grp(F.D(9)), F.Grp(F.D(2)), F.Id("b"), F.Caret, F.D(2), F.Open,
                    F.Id("arcsin"), F.Open, F.D(1), F.Slash, F.Id("b"), F.Close,
                    F.Minus, F.Pi, F.Slash, F.D(4), F.Close))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("The Horodecki criterion supplies the spectral interpretation of scoreSq. " +
                        "The volume derivation gives V(T) = 8/3 by integrating affine rectangular sections. " +
                        "Permutations and even sign flips give 24 equal-volume chambers up to null order ties. " +
                        "In the chamber (x, −y, z) with x ≥ y ≥ z ≥ 0, the strict tail gives " +
                        "b/√2 < x ≤ 1 and √(b²−x²) < y ≤ x. The z interval is [x+y−1, y].")),
                    Paragraph(Text("At b = 1 the result is 3/2 + 3√2/2 − 9π/8. " +
                        "At b = √2 the strict event is empty and the volume tail is zero.")),
                    Paragraph(Text("Both threshold bounds are needed for the displayed formula. " +
                        "These written examples are uncompiled in Lean. At b = 0, Lean's real square root " +
                        "vanishes on −x², giving 9∫₀¹ x(1−x) dx = 3/2, while F(0) ≤ 1 by normalization. " +
                        "At b = 2, each physical correlation magnitude is at most 1, so scoreSq ≤ 2 < 4 " +
                        "and F(2) = 0. The integral from √2 to 1 is negative because the limits are reversed " +
                        "and (1−x)(x−√(4−x²)) > 0 for 1 < x < √2, with both factors negative there."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-volume-tail"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_cubic_limit"),
                H("Cubic decay at the upper endpoint"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("b"), F.To, F.Open, F.Sqrt, F.Grp(F.D(2)), F.Close, F.Caret, F.Minus,
                    F.Implies, F.Sp, F.Id("F"), F.Open, F.Id("b"), F.Close, F.Slash,
                    F.Open, F.D(2), F.Minus, F.Id("b"), F.Caret, F.D(2), F.Close, F.Caret, F.D(3),
                    F.To, F.Frac, F.Grp(F.D(3)), F.Grp(F.D(6, 4))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The approach is through real thresholds strictly below √2. " +
                    "Rationalizing the square-root difference bounds F(b) between " +
                    "3(1−b/√2)³ and the same quantity times a factor tending to one. " +
                    "Dividing by (2−b²)³ gives the constant 3/64."))),
                DescribeRole.Theorem))));
}
