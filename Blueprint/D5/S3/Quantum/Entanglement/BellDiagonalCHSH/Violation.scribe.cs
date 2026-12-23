using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class ViolationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict spin CHSH violation on concurrence slices.",
        H("Strict spin CHSH violation on concurrence slices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("saturation"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_saturated"),
                H("The saturation plateau"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("cstar"), F.Le, F.Sp, F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp,
                    F.Id("P"), F.Open, F.Id("c"), F.Close, F.Eq, F.D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The critical concurrence c* is (3/√2−1)/2. At c = c*, each corner has one nonviolating state, its centroid, which has zero slice area. For c* < c < 1 the nonviolating set is empty in each corner."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("threshold-sublevel"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_sublevel"),
                H("The unique threshold state"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("sublevel"), F.Open, F.Id("cstar"), F.Comma, F.D(1), F.Close,
                    F.Eq, F.OpenBrace, F.Id("centroid"), F.Open, F.Id("cstar"), F.Close,
                    F.CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the reference Φ⁺ corner, each pair sum is bounded by twice the centroid coordinate. Since the three pair sums add to a fixed value, equality forces all three coordinates to agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("threshold-score"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_centroid_score"),
                H("Equality at the centroid"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("score"), F.Open, F.Id("centroid"), F.Open, F.Id("cstar"), F.Close,
                    F.Close, F.Eq, F.D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The centroid in the reference Φ⁺ corner at c = c* has spectral score exactly one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simplex-coupling"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.simplex_score_strict"),
                H("Strict pointwise increase on the coupled simplex"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Lt, F.Id("c"), F.Lt, F.Id("d"), F.Lt,
                    F.D(1), F.Comma, F.Id("p"), F.InMacro, F.Sp, F.Id("slice"), F.Open, F.D(0),
                    F.Close, F.Implies, F.Sp, F.Id("score"), F.Open, F.Id("c"),
                    F.Comma, F.Id("simplexChart"), F.Open, F.Id("c"), F.Comma,
                    F.Id("p"), F.Close, F.Close, F.Lt, F.Id("score"), F.Open,
                    F.Id("d"), F.Comma, F.Id("simplexChart"), F.Open, F.Id("d"),
                    F.Comma, F.Id("p"), F.Close, F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The chart transports the same point of the reference slice at zero to the two concurrence slices in the Φ⁺ corner. At least one coordinate of each pair increases, and nonnegativity gives strict increase of the squared pair sum. At the untransported point (1/2, 1/2) the scores at c = 1/16 and d = 1/8 both equal the square root of 1/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-increase"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_strictMono"),
                H("Strict increase of the area fraction"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Lt, F.Id("c"), F.Lt, F.Id("d"), F.Le, F.Sp,
                    F.Id("cstar"), F.Implies, F.Sp, F.Id("P"), F.Open, F.Id("c"), F.Close,
                    F.Lt, F.Id("P"), F.Open, F.Id("d"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An interior point on the path from centroid to vertex crosses at an intermediate concurrence. Its open neighborhood has positive area and different outcomes at the two given concurrences."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-concurrence"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_half"),
                H("Exact fraction at concurrence one half"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("P"), F.Open, F.D(1), F.Slash, F.D(2), F.Close,
                    F.Eq, F.D(2, 1), F.Slash, F.D(5), F.Minus, F.D(2, 4),
                    F.Id("arctan"), F.Open, F.D(1), F.Slash, F.D(7), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At concurrence one half the circular cutoff is one. Substituting the explicit crossing into the cumulative distribution and taking a complementary angle gives the arctangent expression."))),
                DescribeRole.Theorem))));
}
