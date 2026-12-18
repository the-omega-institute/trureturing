using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class TwoCellComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/TwoCellComparison.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Call(string name, Formula argument) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, argument, Close);

    private static Formula Unit { get; } = Seq(Operatorname, Grp(F.Id("unitary")), Open, Mathbb, Grp(F.Id("H")), Close);

    private static Formula Space { get; } = Seq(Unit, Sp, Times, Sp, Unit);

    private static Formula C { get; } = F.Id("C");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-cell joint reading with weight epsilon is the reading of a ternary comparison structure "
        + "exactly when 0 <= epsilon < 1.",
        H("Ternary comparison structures on two quaternion cells"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-cell-comparison-model"),
                DeclarationHandle.Create(Prefix + "twoCellModel"),
                H("Two-cell comparison structure with weight epsilon"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 0 <= epsilon < 1 the structure on pairs of unit quaternions takes the transfer "
                    + "of the product of two copies of the quaternion model, which acts on each cell "
                    + "separately, and takes the joint reading with weight epsilon as its reading. "
                    + "Symmetry, transfer invariance and the Gram condition hold because the reading is "
                    + "symmetric, is built from the single-cell readings, and has nonnegative Gram "
                    + "forms for -1 <= epsilon <= 1. Nonnegativity uses the least value min(0, epsilon) "
                    + "together with epsilon >= 0, and the identification of configurations with "
                    + "reading one uses epsilon < 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-cell-comparison-range"),
                DeclarationHandle.Create(Prefix + "exists_ternaryComparison_reading_iff"),
                H("Exact range of weights"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Exists, Sp, C, Sp, InMacro, Sp, Call("TernaryComparison", Space), Comma, Esc,
                    Call("kappa", C), Sp, Eq, Sp, Subscript(Kappa, Varepsilon), Close, Sp, Iff, Sp,
                    D(0), Sp, Le, Sp, Varepsilon, Sp, Land, Sp, Varepsilon, Sp, Lt, Sp, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A ternary comparison structure on pairs of unit quaternions whose reading is "
                        + "the joint reading of weight epsilon exists exactly when 0 <= epsilon < 1. The "
                        + "forward direction uses only the axioms of the reading, so it holds for every "
                        + "transfer; the structure defined above, with the componentwise transfer, is "
                        + "the witness of the backward direction. For 0 < epsilon < 1 the joint "
                        + "reading differs from the product of the two single-cell readings: at the "
                        + "joint flip it equals epsilon while the product equals 0. So the single-cell "
                        + "readings do not determine the reading of two cells.")),
                    Paragraph(Text(
                        "If such a structure exists, its reading is nonnegative, and at the joint flip "
                        + "(-x1, -x2) the joint reading equals epsilon, so epsilon >= 0. Its Gram forms "
                        + "are nonnegative, and the Gram criterion gives epsilon <= 1. At epsilon = 1 "
                        + "the joint flip of (1, 1) would have reading one; the structure identifies "
                        + "configurations with reading one, but (-1, -1) differs from (1, 1). "
                        + "Conversely, for 0 <= epsilon < 1 the structure defined above has this "
                        + "reading.")),
                    Paragraph(Text(
                        "Both ends of the range are sharp. A negative weight gives the negative reading "
                        + "epsilon at the joint flip, and the weight one identifies a configuration with "
                        + "its joint flip."))),
                DescribeRole.Theorem))));
}
