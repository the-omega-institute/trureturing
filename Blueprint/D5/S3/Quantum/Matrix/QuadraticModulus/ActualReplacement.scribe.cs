using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class ActualReplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An actual same-exponent common test gives literal fixed-modulus replacements.",
        H("Actual tuple replacements at every real exponent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-actual-finite-tuple-replacements"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/ActualReplacement.exists_finite_actual_tuple_replacements"),
                H("Every finite real p at least one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite literal tuple of complex "
                    + "square matrices on a nonempty finite carrier and any "
                    + "real p at least one, there exist ONE full rectangular "
                    + "test Y and an actual replacement in EACH SAME slot. "
                    + "Every individual Q is preserved. Both actual Hermitian "
                    + "component traces are preserved, and the actual sum "
                    + "of the individual Q matrices is exactly preserved. "
                    + "Y norms the OLD total's actual Cartesian stack at "
                    + "that SAME p. For each slot carry the entire original "
                    + "and both full Hermitian tests induced by Y into its "
                    + "own actual minimum-mode chart. Its explicit gain is "
                    + "twice the evaluated compatible support radical minus "
                    + "twice the original coupling pairing. Every gain is "
                    + "nonnegative. The pairing of Y with the NEW total "
                    + "minus its pairing with the OLD total is EXACTLY "
                    + "the sum of those gains. The Schatten p quantity of "
                    + "Q of the NEW total is at least the old quantity "
                    + "plus that sum. The total may change, and the old "
                    + "normer is only a test at the new total. All phases, "
                    + "singular originals and zero inputs are included. "
                    + "There is no copied-slot collapse or change of exponent, "
                    + "and no original sharp constant is evaluated."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-actual-operator-tuple-replacements"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/ActualReplacement.exists_operator_actual_tuple_replacements"),
                H("The direct operator endpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every such actual tuple, the same "
                    + "conclusion holds for the operator norm of Q of the "
                    + "total. The common rectangular test is constructed "
                    + "using the direct trace/operator dual endpoint. It "
                    + "attains the old operator norm, has the exact sum of "
                    + "evaluated per-slot pairing gains at the new total, "
                    + "and gives at least that sum of actual operator norm "
                    + "improvements. Every individual Q, both component "
                    + "traces, the literal slots and the exact sumQ remain "
                    + "preserved. No global nonnegative price, sharp upper "
                    + "constant or same-value matching for the original "
                    + "problem follows from this replacement theorem."))), DescribeRole.Theorem))));
}
