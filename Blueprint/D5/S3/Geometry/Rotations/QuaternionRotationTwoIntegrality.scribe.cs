using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class QuaternionRotationTwoIntegralityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer quaternion rotations are integral at two.",
        H("The Rotation of an Integer Quaternion Is Integral at Two"),
        Blocks(
            Paragraph(Text(
                "Let a, b, c and d be integers and N = a² + b² + c² + d². The rotation "
                + "v ↦ q v q⁻¹ of q = a + b i + c j + d k, multiplied by N, has the integer "
                + "numerators a² + b² - c² - d², a² - b² + c² - d² and a² - b² - c² + d² on the "
                + "diagonal and 2(bc - ad), 2(bd + ac), 2(bc + ad), 2(cd - ab), 2(bd - ac) and "
                + "2(cd + ab) off it. The source is "
                + "https://github.com/the-omega-institute/trureturing-books/issues/10592 , where a "
                + "rotation with rational entries describes a gate and the power of two in the "
                + "denominators of Pauli expectations is conserved by the gates.")),
            Result("quaternion-rotation-eight-even", "two_dvd_of_eight_dvd_normSq",
                "Eight forces even components",
                "If 8 divides N, then a, b, c and d are all even. Hence, when the components are "
                + "not all even, the power of two dividing N is 1, 2 or 4. The proof uses that "
                + "squares are 0 or 1 modulo 4 according to parity, so 4 | N forces one common "
                + "parity, and that odd squares are 1 modulo 8, so four odd components give "
                + "N ≡ 4 modulo 8. The modulus 8 cannot be lowered to 4: a = b = c = d = 1 gives "
                + "N = 4 with all components odd. This is Lemma 3.4 of Goswick, Kiss, Moussong and "
                + "Simányi (J. Number Theory 132 (2012) 37–53; arXiv:0806.3943v2, p. 8), stated "
                + "there for primitive quaternions; scaling by an odd integer gives the general "
                + "form.", Attested),
            Result("quaternion-rotation-two-integral-row", "two_pow_dvd_normSq_iff_row",
                "Integrality at two, row by row",
                "For every natural number k and every row index i, 2^k divides N if and only if "
                + "2^k divides the three numerators in row i. So the power of two in N equals the "
                + "least power of two among the numerators of any single row, and every entry of "
                + "the rotation matrix has an odd denominator in lowest terms. In particular, "
                + "N ≡ 2 modulo 4 makes the three diagonal numerators even, and N ≡ 4 modulo 8 "
                + "makes all nine numerators divisible by 4. The forward direction is a descent: "
                + "the cases k = 1 and k = 2 follow from the parity argument above, and for k ≥ 3 "
                + "the previous result halves all four components, which divides N and every "
                + "numerator by 4. The converse holds because the squares of the three numerators "
                + "in each row sum to N². No diagonal version holds: a = b = c = d = 1 gives "
                + "N = 4 and three zero diagonal numerators. The prime 2 cannot be replaced by an "
                + "odd prime: a = b = c = 1, d = 0 gives N = 3 and the first diagonal numerator 1. "
                + "Goswick, Kiss, Moussong and Simányi prove the primitive case: E(β) divided by "
                + "the power of two in N(β) is primitive with one odd entry in each row and "
                + "column (arXiv:0806.3943v2, Theorem 3.3 and Lemma 3.5). This module states it "
                + "for all integers and row by row.", Related),
            Result("quaternion-rotation-two-integral-col", "two_pow_dvd_normSq_iff_col",
                "Integrality at two, column by column",
                "For every natural number k and every column index j, 2^k divides N if and only "
                + "if 2^k divides the three numerators in column j. The forward direction is the "
                + "same descent as for rows, and the converse holds because the squares of the "
                + "three numerators in each column also sum to N². Together with the row version, "
                + "this gives the equivalence with divisibility of all nine numerators.", Related))));

    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Algebra/goswick2012sums");

    private static AssessedProvenance Attested => AssessedProvenance.FromLiterature(Source);

    private static AssessedProvenance Related => AssessedProvenance.FromRepo(Source);

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string description,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), DescribeRole.Theorem);
}
