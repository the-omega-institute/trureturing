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
            Describe.Lean(DescribeId.Create("order-lower-bound"),
                DeclarationHandle.Create(Prefix + "order_lower_bound"), H("Order at least twenty-one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At the common dilation 2²⁰, the three adjacent selector rows and "
                        + "the 21 observation rows have determinant 58 at x = 2 modulo 101.")),
                    Paragraph(Text("For every nonnegative k, a homogeneous equation with nonzero last "
                        + "coefficient over ℚ[x] or ℚ(x) has k ≥ 21."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-of-annihilating-row"),
                DeclarationHandle.Create(Prefix + "order_of_annihilating_row"),
                H("Observation projection of a relation on the stack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A relation on the level-21 matrix yields a homogeneous "
                    + "equation on the scalar series, because its first three terms vanish "
                    + "on the coordinate series. The final minor has residue 28 modulo 101 "
                    + "at x = 2, so a relation with that minor as its last coefficient attains order 21."))),
                DescribeRole.Lemma))));
}
