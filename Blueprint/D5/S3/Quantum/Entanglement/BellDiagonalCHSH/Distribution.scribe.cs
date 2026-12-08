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
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(Paragraph(Text("Set A = √2(1+2c)/3, B = (1+c)/√2 and U = √(1+c²). The radius R is real. Between the support endpoints, k = (9A + √(10R²−9A²))/10 and m = min(B,R). In the displayed formula J(u) = (u√(R²−u²) + R² arcsin(u/R))/2 on 0 ≤ u ≤ R. The cited Horodecki criterion identifies the spectral score with half of the optimized spin CHSH value."))),
                DescribeRole.Theorem))));
}
