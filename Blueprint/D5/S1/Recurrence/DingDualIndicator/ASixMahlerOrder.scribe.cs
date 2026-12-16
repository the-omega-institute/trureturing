using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingASixMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common-dilation matrix gives a lower bound of twenty-one for Ding's modulus-six series.",
        H("The order lower bound for Ding’s modulus-six indicator series"),
        Blocks(
            Describe.Lean(DescribeId.Create("rational-mahler-order"),
                DeclarationHandle.Create(Prefix + "HasRationalMahlerOrder"), H("Order over rational functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every series A in ℚ[[x]] and every k ≥ 0, order k means that some tuple of rational functions p₀, …, pₖ with pₖ ≠ 0 gives ∑ᵢ pᵢ(x)A(x^(2ⁱ)) = 0 in ℚ((x)). Rational functions act by expansion at zero.")),
                    Paragraph(Text("At common dilation 2²⁰, the three selector rows and 21 observation rows give a determinant of 58 at x = 2 modulo 101. Completeness of the polynomial relation module excludes orders through 20. Clearing a common nonzero denominator transfers that lower bound to rational functions."))),
                DescribeRole.Definition))));
}
