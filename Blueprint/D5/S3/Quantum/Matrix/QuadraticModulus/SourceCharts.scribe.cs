using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class SourceChartsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every actual complex original has a full minimum-mode Hermitian block chart.",
        H("Actual minimum-mode coordinates"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-actual-minimum-mode-chart"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/SourceCharts.exists_actual_minimum_chart"),
            H("The original determines its whole chart"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let N be any nonempty finite index type and A "
                + "any complex N-by-N matrix. Choose an actual minimum eigenvalue "
                + "index j of Q(A). Every other eigenvalue is at least its "
                + "eigenvalue. Conjugate by Q(A)'s actual orthonormal eigenbasis "
                + "and reindex the whole carrier as Unit plus the indices "
                + "different from j. This is a full complex star algebra "
                + "equivalence, not a compression. It carries Q(A) to its "
                + "actual diagonal eigenvalue matrix and preserves the full "
                + "complex trace. Write the actual Hermitian components of "
                + "the transformed A as scalar h, complementary Hermitian "
                + "blocks B and TWO full complex columns W. They reconstruct "
                + "that very transformed A. Their complete complex cancellation "
                + "sum_a (B_a+h_a I)w_a is zero. Every test and source is "
                + "carried through the SAME equivalence. All zero, singular, "
                + "repeated-eigenvalue and nonnormal inputs are included; "
                + "no equality between rank(A) and rank(Q(A)) is used."))),
            DescribeRole.Theorem))));
}
