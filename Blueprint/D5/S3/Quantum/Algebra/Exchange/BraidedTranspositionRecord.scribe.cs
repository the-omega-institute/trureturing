using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Exchange;

internal sealed class BraidedTranspositionRecordDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Braided exchanges with vanishing antisymmetrizer give three axes and pair records.",
        H("Pair Records on Three Two-Level Cells"),
        Blocks(
            Paragraph(Text(
                "Let s and t be elements of a ring with s² = t² = 1, s t s = t s t and "
                + "1 + s t + t s = s + t + s t s, so that the antisymmetrizer "
                + "1 - s - t - s t s + s t + t s vanishes. On three two-level cells the exchange "
                + "operators of cells (1,2) and (2,3) satisfy these relations because three "
                + "two-dimensional factors carry no totally antisymmetric tensor. With 3 invertible, "
                + "P = (s + t + s t s)/3 and Q = 1 - P. The three axes are x = s - P, y = t - P and "
                + "z = s t s - P, and the chirality is k = x y - y x. The source is "
                + "https://github.com/the-omega-institute/trureturing-books/issues/10592 . "
                + "Each hypothesis is needed: in the rationals s = 1, t = -1 satisfies every "
                + "relation except the braid relation, and s = t = -1 satisfies every relation "
                + "except the vanishing antisymmetrizer; in both cases P² ≠ P.")),
            Result("braided-sym-absorbing", "sym_absorbing", "Absorbing symmetrizer",
                "P is idempotent, and P s = s P = P, P t = t P = P and P (s t s) = (s t s) P = P. "
                + "In particular P commutes with the three exchanges."),
            Result("braided-axes", "axes_relations", "Three axes",
                "x + y + z = 0, x² = y² = z² = Q, and x y + y x = y z + z y = z x + x z = -Q. "
                + "Thus the axes behave like three coplanar unit vectors at 120 degrees."),
            Result("braided-chirality", "chir_relations", "Chirality",
                "k = s t - t s, k² = -3 Q, and k anticommutes with each of x, y and z."),
            Result("braided-pair-record", "pinch_relations", "Pair record",
                "With 2 also invertible, let T = (1 + s)/2 and N = (1 - s)/2 and record by "
                + "u ↦ T u T + N u N. The record keeps x and P, sends y and z to -x/2 and sends k "
                + "to 0."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(description))), DescribeRole.Theorem);
}
