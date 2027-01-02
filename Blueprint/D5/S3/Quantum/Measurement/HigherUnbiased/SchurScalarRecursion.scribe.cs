using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class SchurScalarRecursionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All-length reciprocal comparison, final-zero contradiction, exact equality descent and simple-cycle scalar telescoping.",
        H("All-order scalar Schur recurrence"),
        Blocks(
            Paragraph(Text("The written full all-order selected-sum proof converts positive diagonal Schur blocks to a scalar comparison recursion. This module proves the recurrence induction and equality descent for any formal polynomial evaluation sequence with the stated recurrence and signs, and the telescoping factor over a simple directed path. The literal padded-polynomial recurrence is linked by the companion PaddedSchurPolynomial module.")),
            Describe.Lean(DescribeId.Create("target"), DeclarationHandle.Create(Module + "target"),
                H("Formal resolvent trace target"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The target sequence is zero at size zero and m times alpha times the quotient of the previous and current polynomial values at positive size."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("denom"), DeclarationHandle.Create(Module + "denom"),
                H("Actual Schur comparison denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized average inverse-diagonal trace divides by alpha to give x plus m times alpha minus x plus one times the preceding mean resolvent trace."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("formal"), DeclarationHandle.Create(Module + "Formal"),
                H("Formal scalar polynomial recurrence condition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formal evaluation sequence starts at one and x and obeys the exact three-term recurrence."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("target-denom"), DeclarationHandle.Create(Module + "target_denom"),
                H("Formal target denominator ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Dividing the scalar polynomial recurrence yields the ratio of consecutive polynomial values."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("target-step"), DeclarationHandle.Create(Module + "target_step"),
                H("Formal reciprocal comparison step"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The next formal trace target is the positive-count numerator divided by the formal denominator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lower-step"), DeclarationHandle.Create(Module + "lower_step"),
                H("One scalar Schur comparison step"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The denominator decreases when preceding actual mean trace increases; reciprocal order gives the next lower bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recurrence-lower"), DeclarationHandle.Create(Module + "recurrence_lower"),
                H("All proper trace lower bounds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Induction in the number of settings propagates the scalar lower bound for every proper subset size."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("final-denominator-nonpositive"), DeclarationHandle.Create(Module + "final_denominator_nonpositive"),
                H("Final formal root rules out positive Schur trace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a zero final polynomial value the actual denominator is nonpositive, contradicting the strict comparison assumption if positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equality-step"), DeclarationHandle.Create(Module + "equality_step"),
                H("Strict reciprocal equality descent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality at the later trace forces equality of the preceding trace by strict reciprocal monotonicity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("final-trace-equality"), DeclarationHandle.Create(Module + "final_trace_equality"),
                H("Equality fixes every proper average trace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonnegative final Schur denominator at the formal root forces equality in every preceding step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("step-from-trace-product"), DeclarationHandle.Create(Module + "step_from_trace_product"),
                H("Actual trace product supplies the reciprocal step"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite averaged inverse-trace Cauchy product gives exactly the scalar comparison inequality after normalizing block count and mean dimension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalar-path-telescope"), DeclarationHandle.Create(Module + "scalar_path_telescope"),
                H("Scalar directed-path factors telescope"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A product of consecutive polynomial ratios over any finite path telescopes exactly to the endpoint ratio, for nonzero proper values."))), DescribeRole.Theorem)
        )));
}
