using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class DistributionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conditional Bell-diagonal CHSH distribution.",
        H("The conditional Bell-diagonal CHSH distribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("slice-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.volume_slice"),
                H("Area in the plane chart"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp, F.Id("V"), F.Open,
                    F.Id("S"), F.Close, F.Eq, F.Open, F.D(1), F.Minus,
                    F.Id("c"), F.Close, F.Caret, F.D(2), F.Slash, F.D(2)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six congruent sectors give the full projected area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sector-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_eq_sectorCDF"),
                H("Reduction to a single sector"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp, F.Id("F"), F.Open,
                    F.Id("c"), F.Comma, F.Id("R"), F.Close, F.Eq, F.Id("sectorCDF"),
                    F.Open, F.Id("c"), F.Comma, F.Id("R"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The spectral score is invariant under permutations. The same factor multiplies the sublevel area and the full area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_exact"),
                H("The conditional cumulative distribution"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Lt, F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp,
                    F.Id("F"), F.Open, F.Id("c"), F.Comma, F.Id("R"), F.Close,
                    F.Eq, F.D(0), F.Open, F.Id("R"), F.Le, F.Sp, F.Id("A"),
                    F.Close, F.Comma, F.D(1), F.Open, F.Id("U"), F.Le, F.Sp,
                    F.Id("R"), F.Close, F.Comma, F.D(1, 2), F.Open, F.D(3),
                    F.Open, F.Id("k"), F.Minus, F.Id("A"), F.Close, F.Caret,
                    F.D(2), F.Slash, F.D(2), F.Plus, F.Id("J"), F.Open,
                    F.Id("m"), F.Close, F.Minus, F.Id("J"), F.Open, F.Id("k"),
                    F.Close, F.Close, F.Slash, F.Open, F.D(1), F.Minus,
                    F.Id("c"), F.Close, F.Caret, F.D(2), F.Open, F.Id("A"),
                    F.Lt, F.Id("R"), F.Lt, F.Id("U"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Below or at the lower support endpoint the sublevel area is zero. At or above the upper support endpoint it is full. Between the endpoints, k is the larger quadratic root (9A + sqrt(10R squared - 9A squared)) / 10 and m is min(B, R). J is the circular primitive from the triangle and disk construction. The Horodecki criterion identifies the spectral score with half of the optimized spin CHSH value."))),
                DescribeRole.Theorem))));
}
