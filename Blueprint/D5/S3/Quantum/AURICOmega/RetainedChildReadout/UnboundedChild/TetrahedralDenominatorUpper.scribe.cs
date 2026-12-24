using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class TetrahedralDenominatorUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tetrahedral approximation at a fixed denominator budget",
        H("Tetrahedral approximation at a fixed denominator budget"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-gaussian-rational-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.gaussian_density_error_upper"),
                H("Quadratic upper bound with one Gaussian-rational child level"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every sufficiently large budget D, the Gaussian-rational model admits a positive semidefinite trace-one input with denominator at most D and total variation error at most C/D². The Gram matrix is affine in the slope t. Completing the square proves positivity for t² ≤ 3, and the normalized table at t = √3 is the tetrahedral target. The positive solutions of a² − 3b² = −2 give slopes a/b approaching √3 from below. The next b is less than four times the current b. Choosing the last b with 288b ≤ D and bounding the derivatives of the normalized entries gives the stated rate. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1521)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-real-rational-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.real_density_error_upper"),
                H("Quadratic upper bound with two real-rational child levels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the Gaussian-rational bound at the integer budget ⌊D/2⌋. Trace-one realification preserves the normalized table and converts a common Gaussian denominator d to the integer denominator 2d. For D ≥ 3, D ≤ 3⌊D/2⌋, which supplies the real-rational error constant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-plus-spinor"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.plusSpinor"),
                H("Four vectors depending on a slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a real slope t the four vectors of ℂ² are (1, 0), (t/3, (t/3)(1 + i)), (t/3, −t/6 − 1/2 + (−t/6 + 1/2)i) and (t/3, −t/6 + 1/2 + (−t/6 − 1/2)i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tetrahedral-inner-two"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.innerTwo"),
                H("Standard Hermitian form in two coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The form is conjugate-linear in its first argument: the sum over the two coordinates of the conjugate of u times v."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tetrahedral-spinors-unit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_unit"),
                H("Unit length at the tetrahedral slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If t² = 3, each of the four vectors has length one. At t = 0 the second vector is zero, so the condition on the slope is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-spinors-cross"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.spinors_cross"),
                H("Equal overlaps at the tetrahedral slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If t² = 3, any two distinct vectors among the four have squared overlap 1/3. Hence their Bloch vectors are the vertices of a regular tetrahedron."))),
                DescribeRole.Theorem))));
}
