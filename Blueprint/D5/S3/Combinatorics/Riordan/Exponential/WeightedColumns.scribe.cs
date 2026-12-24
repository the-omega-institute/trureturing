using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class WeightedColumnsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialfiberproducts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted coefficient columns realize the formal substitution product by finite matrix multiplication.",
        H("Weighted Riordan columns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-entry"), DeclarationHandle.Create(Owner + "entry"),
                H("Weighted entries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Multiply the coefficient in degree n of A times F to the kth power by w(n)/w(k). The exponential residue group uses w(n) = (ℓn+r)!. The Lean definition takes a weight sequence over an arbitrary field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weighted-product"), DeclarationHandle.Create(Owner + "entry_mul_range"),
                H("Product of weighted columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For nonzero weights and F with zero constant coefficient, the product column has multiplier A times B composed with F and substitution G composed with F. Truncating at the row index gives the finite sum of entry products. The two initial columns recover both symbols when the multiplier is a unit."))),
                DescribeRole.Theorem)),
        []));
}
