using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class SliceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Bell correlation tetrahedron and its ordered sector.",
        H("The Bell correlation tetrahedron and its ordered sector"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("corner-slice"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_slice_iff"),
                H("The positive concurrence plane"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.Gt, F.D(0), F.Implies, F.Open, F.Id("physical"),
                    F.Land, F.Sp, F.Id("C"), F.Eq, F.Id("c"), F.Land, F.Sp, F.Id("p"),
                    F.Open, F.D(0), F.Close, F.Eq, F.Id("maxWeight"), F.Close,
                    F.Iff, F.Open, F.Id("x"), F.Ge, F.Sp, F.Id("c"), F.Land, F.Sp,
                    F.Id("y"), F.Ge, F.Sp, F.Id("c"), F.Land, F.Sp, F.Id("z"), F.Ge, F.Sp,
                    F.Id("c"), F.Land, F.Sp, F.Id("x"), F.Plus, F.Id("y"), F.Plus,
                    F.Id("z"), F.Eq, F.D(1), F.Plus, F.D(2), F.Id("c"),
                    F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the reference Φ⁺ corner, the signed triple is (x, −y, z). The distinguished Bell weight exceeds one half and fixes the sum of the unsigned coordinates. On this plane the signed triple gives the following weights in Bell order.")),
                    Paragraph(Math(F.Disp(F.Seq(
                        F.Id("p"), F.Eq, F.Open, F.Open, F.D(1), F.Plus, F.Id("c"),
                        F.Close, F.Slash, F.D(2), F.Comma, F.Open, F.Id("z"),
                        F.Minus, F.Id("c"), F.Close, F.Slash, F.D(2), F.Comma,
                        F.Open, F.Id("x"), F.Minus, F.Id("c"), F.Close, F.Slash,
                        F.D(2), F.Comma, F.Open, F.Id("y"), F.Minus, F.Id("c"),
                        F.Close, F.Slash, F.D(2), F.Close)))),
                    Paragraph(Text("Nonnegativity of the remaining three weights gives the three side inequalities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.ordered_iff_rotate"),
                H("The ordered triangle"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("p"), F.InMacro, F.Sp, F.Id("ordered"), F.Open, F.Id("c"), F.Close,
                    F.Iff, F.Sp, F.Id("A"), F.Le, F.Sp, F.Id("u"), F.Le, F.Sp, F.Id("B"),
                    F.Land, F.D(0), F.Le, F.Sp, F.Id("v"), F.Le, F.D(3),
                    F.Open, F.Id("u"), F.Minus, F.Id("A"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The orthogonal change of coordinates takes the three sides of the ordered region to the base, the sloping side and the vertical line at the right endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_ordered"),
                H("Area of the ordered sector"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp, F.Id("V"), F.Open,
                    F.Id("ordered"), F.Open, F.Id("c"), F.Close, F.Close, F.Eq,
                    F.Open, F.D(1), F.Minus, F.Id("c"), F.Close, F.Caret,
                    F.D(2), F.Slash, F.D(1, 2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant of the orthogonal map has absolute value one. Integrating the linear height gives the ordered area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-sectors"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_slice_inter"),
                H("Permutation-invariant area"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("MeasurableSet"), F.Open, F.Id("E"), F.Close, F.Comma,
                    F.Open, F.Forall, F.Sp, F.Id("j"), F.Comma, F.Id("p"), F.Comma,
                    F.Id("permute"), F.Open, F.Id("c"), F.Comma, F.Id("j"),
                    F.Comma, F.Id("p"), F.Close, F.InMacro, F.Sp, F.Id("E"),
                    F.Iff, F.Sp, F.Id("p"), F.InMacro, F.Sp, F.Id("E"), F.Close,
                    F.Implies, F.Sp, F.Id("V"), F.Open, F.Id("I"), F.Open,
                    F.Id("S"), F.Comma, F.Id("E"), F.Close, F.Close, F.Eq, F.D(6), F.Id("V"), F.Open,
                    F.Id("I"), F.Open, F.Id("ordered"), F.Open, F.Id("c"), F.Close,
                    F.Comma, F.Id("E"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write I for set intersection and S for slice(c). The index j runs over the six permutations and p runs over the plane chart. For measurable E satisfying the displayed invariance, the six coordinate orderings cover the intersection. The affine permutations preserve planar area, and two sectors can intersect only on lines of measure zero."))),
                DescribeRole.Theorem))));
}
