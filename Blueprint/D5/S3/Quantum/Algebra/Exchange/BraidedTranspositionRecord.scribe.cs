using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Exchange;

internal sealed class BraidedTranspositionRecordDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Algebra/Exchange/BraidedTranspositionRecord.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Braided exchanges: axes, chirality and pair records, with antisymmetry equivalences.",
        H("Pair Records on Three Two-Level Cells"),
        Blocks(
            Paragraph(Text(
                "Let s and t be elements of a ring with 3 invertible. Put P = (s + t + s t s)/3, "
                + "Q = 1 - P, x = s - P, y = t - P, z = s t s - P and k = x y - y x. A braided pair "
                + "satisfies s² = 1, t² = 1 and s t s = t s t. The antisymmetry condition is "
                + "1 + s t + t s = s + t + s t s, i.e. the antisymmetrizer "
                + "1 - s - t - s t s + s t + t s vanishes. On three two-level cells the exchange "
                + "operators of cells (1,2) and (2,3) satisfy all four conditions because three "
                + "two-dimensional factors carry no totally antisymmetric tensor. The source is "
                + "https://github.com/the-omega-institute/trureturing-books/issues/10592 . "
                + "Each theorem assumes only what it uses.")),
            Result("braided-axes-sum", "axes_sum", "Sum of the axes",
                "For all s and t, x + y + z = 0."),
            Result("braided-pair-record", "pinch_relations", "Pair record",
                "With 2 also invertible, let T = (1 + s)/2 and N = (1 - s)/2 and record by "
                + "u ↦ T u T + N u N. If s² = 1, then for every t the record keeps x and P, sends "
                + "y and z to -x/2 and sends k to 0. The condition s² = 1 is needed: in the "
                + "rationals s = 0, t = 1 gives x = -1/3 while the record sends x to x/2."),
            Result("braided-sym-absorbing", "sym_absorbing_iff", "Absorbing symmetrizer",
                "For a braided pair, P is idempotent and P s = s P = P, P t = t P = P and "
                + "P (s t s) = (s t s) P = P if and only if the antisymmetry condition holds."),
            Result("braided-axes", "axes_relations_iff", "Three axes",
                "For a braided pair, x² = y² = z² = Q and x y + y x = y z + z y = z x + x z = -Q "
                + "if and only if the antisymmetry condition holds. Then the axes behave like "
                + "three coplanar unit vectors at 120 degrees."),
            Result("braided-chirality", "chir_relations", "Chirality",
                "For a braided pair, k = s t - t s and k anticommutes with each of x, y and z. "
                + "The antisymmetry condition is not used."),
            Result("braided-chirality-square", "chir_sq_iff", "Square of the chirality",
                "For a braided pair, k² = -3 Q if and only if the antisymmetry condition holds."),
            Paragraph(Text(
                "None of the four conditions follows from the other three, and dropping any one "
                + "breaks the conclusions above. All examples are in the rationals. "
                + "For s = 1, t = -1 only the braid relation fails; the antisymmetry condition "
                + "holds but P = -1/3 is not idempotent. For s = t = -1 only the antisymmetry "
                + "condition fails, and P = -1 is not idempotent. For s = 0, t = 1 only s² = 1 "
                + "fails; the antisymmetry condition holds but P = 1/3 is not idempotent. For "
                + "s = 1, t = 0 only t² = 1 fails; the antisymmetry condition holds but P = 1/3 "
                + "is not idempotent.")))));

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(description))), DescribeRole.Theorem);
}
