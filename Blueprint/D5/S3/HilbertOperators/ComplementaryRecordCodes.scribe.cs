using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class ComplementaryRecordCodesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary extreme sequences give simultaneous infinite-dimensional codes with uniform leakage and exact heralded recovery.",
        H("Complementary Hilbert record codes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("heralded-inverse-iff"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/ComplementaryRecordCodes.heralded_inverse_iff"),
                H("Sharp coherent single-filter recovery criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For bounded complex-linear A between complete Hilbert spaces and positive probability q, a contraction D with DA equal to the square root of q times the identity exists precisely when the squared output norm is at least q times the squared input norm on every input.")),
                    Paragraph(Text("The lower estimate makes A injective with closed range. Its inverse on that range, scaled by the square root of q and preceded by the orthogonal projection, is the required contraction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complementary-codes"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/ComplementaryRecordCodes.complementary_codes"),
                H("Simultaneous orthogonal retained and emitted codes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two bounded receiving maps obey exact complementary squared norm balance. Each has a weakly null sequence of unit inputs whose image tends to zero. For every positive leakage tolerance less than one, there exist two mutually orthogonal closed subspaces carrying infinite orthonormal families.")),
                    Paragraph(Text("The opposite output norm on each full subspace is bounded by the leakage tolerance times the input norm. Finite-prefix orthogonal subtraction and an alternating selection with geometric leakage budgets yield the two codes, and continuity extends the estimates to their closed spans.")),
                    Paragraph(Text("Each wanted output has a contractive decoder recovering every logical vector with common amplitude equal to the square root of one minus the leakage tolerance squared. The marked radiation application supplies the extreme sequences and exact outgoing record balance as physical inputs."))),
                DescribeRole.Theorem)
        ), []));
}
