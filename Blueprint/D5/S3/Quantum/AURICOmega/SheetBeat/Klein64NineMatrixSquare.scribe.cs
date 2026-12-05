using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class Klein64NineMatrixSquareDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nine traceless rational involutions on the quaternion payload form a three-by-three square. "
        + "Their products give a Jordan law and a commutant law, and dephasing in the three vertex "
        + "frames follows every gate sequence and gives an exact one-step map on coefficients.",
        H("The nine-matrix square of the two-sheet payload"),
        Blocks(
            Paragraph(Text(
                "The payload coordinates are ordered 1, i, j, k, and Z = diag(1, −1), X is the swap and "
                + "W = XZ. The rows of the square are I⊗Z, Z⊗I, Z⊗Z; X⊗I, I⊗X, X⊗X; X⊗Z, Z⊗X, −W⊗W. "
                + "The rows correspond to the axis frame and the two half-integer frames of the 24-cell, "
                + "and each row is diagonal in its own frame. The setting is Quantum Geometry, "
                + "Appendix J.5.")),
            Describe.Lean(
                DescribeId.Create("trace-coefficients"),
                DeclarationHandle.Create(Module + "trace_coefficients"),
                H("Trace pairing of the identity and the square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For rational α and coefficients ζ, the matrix α I + Σ ζ_{bk} P_{bk} has trace 4α, "
                    + "and its product with P_{bk} has trace 4ζ_{bk}. The identity and the nine "
                    + "matrices are therefore linearly independent and the traces recover every "
                    + "coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("transpose-eq-iff-eq-expansion"),
                DeclarationHandle.Create(Module + "transpose_eq_iff_eq_expansion"),
                H("Symmetric matrices are the span of the identity and the square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A rational four-by-four matrix X is symmetric exactly when it equals "
                    + "tr(X) I/4 plus the sum of tr(X P_{bk}) P_{bk}/4. A nonsymmetric matrix differs "
                    + "from its expansion by its antisymmetric part."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("comb-mul-self"),
                DeclarationHandle.Create(Module + "comb_mul_self"),
                H("Jordan law of the square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let C = Σ μ_{bk} P_{bk}. Then C² is |μ|² I plus twice the combination with "
                    + "coefficient μ_{b,k+1} μ_{b,k+2} + ε_k μ_{b+1,k} μ_{b+2,k} at b, k, indices "
                    + "taken mod 3. Here ε = (1, 1, −1): each row multiplies to I and the three "
                    + "columns multiply to I, I and −I."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("commute-square-iff"),
                DeclarationHandle.Create(Module + "commute_square_iff"),
                H("Commutant of one matrix of the square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The matrix α I + Σ ζ P commutes with P_{bk} exactly when every coefficient "
                    + "outside row b and column k vanishes. Two matrices of the square commute when "
                    + "they share a row or a column and anticommute otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frame-dephase-eq"),
                DeclarationHandle.Create(Module + "frameDephase_eq"),
                H("Dephasing in a vertex frame"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Dephasing with retention c in vertex frame a keeps the diagonal in that frame and "
                    + "multiplies the off-diagonal entries by c. For every rational c and every rational "
                    + "matrix Y, symmetric or not, it equals c Y plus 1 − c times the trace-orthogonal "
                    + "projection of Y onto the identity and row a of the square."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gate-product-conj-frame-dephase"),
                DeclarationHandle.Create(Module + "gateProduct_conj_frameDephase"),
                H("Comoving frames along a gate sequence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each native gate is a bilateral Hurwitz multiplication followed by q ↦ conj(q) i. "
                    + "For every finite gate sequence with product G and every vertex frame a there is "
                    + "a vertex frame a′ such that conjugating dephasing in frame a back through G is "
                    + "dephasing in frame a′, with the same frame for every rational retention and "
                    + "every rational matrix. The proof checks that each gate maps the three frames to "
                    + "the three frames up to order and signs and then inducts on the sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frame-dephase-state"),
                DeclarationHandle.Create(Module + "frameDephase_state"),
                H("Dephasing in coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the single-sheet matrix (I + Σ ζ P)/4, dephasing in frame a keeps the three "
                    + "coefficients of row a and multiplies the six others by c."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("square-normalize-frame-dephase-state"),
                DeclarationHandle.Create(Module + "squareNormalize_frameDephase_state"),
                H("One beat in coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Dephase in frame a, square and divide by the trace. With μ the dephased "
                    + "coefficients, the new coefficient at b, k is "
                    + "2(μ_{bk} + μ_{b,k+1} μ_{b,k+2} + ε_k μ_{b+1,k} μ_{b+2,k})/(1 + |μ|²). "
                    + "The formula holds for every rational retention, including negative values, "
                    + "and every rational coefficient vector."))),
                DescribeRole.Theorem))));
}
