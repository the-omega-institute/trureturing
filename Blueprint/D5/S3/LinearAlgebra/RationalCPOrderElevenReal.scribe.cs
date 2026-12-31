using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderElevenRealDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderElevenReal", H("Exact real complete positivity of the rational obstruction"), Blocks(
            Paragraph(Text("This companion uses the same literal eleven-by-eleven rational target from RationalCPOrderEleven, rather than an abstract surrogate. It encodes the thirteen nonnegative weighted atoms by pairs of rationals interpreted at t equal to the positive square root of three divided by four. Exact coefficient multiplication and kernel decision check all Gram entries; real square roots absorb the nonnegative weights to give an ordinary nonnegative factor. The source is the order-eleven compression of Schubr's cycle-and-event field obstruction. Exact real cp-rank twelve and quadratic-field width thirteen remain written-level refinements, not claims of this native module.")),
            Describe.Lean(DescribeId.Create("pair-gram-eq"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderElevenReal.pairGram_eq"),
                H("All 121 exact weighted Gram entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every entry of the thirteen-atom weighted Gram has rational coefficient equal to the literal target and zero coefficient of t. Pair multiplication uses t squared equal to three sixteenths."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-gram"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderElevenReal.weighted_gram"),
                H("Exact real weighted factorization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluation of rational pairs at t preserves multiplication and finite sums, connecting the exact coefficient certificate to the real weighted Gram of the actual target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-factor-nonneg"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_nonneg"),
                H("Ordinary real factor is entrywise nonnegative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every exact atom coordinate is nonnegative and each weight is nonnegative, so multiplying each atom by the square root of its weight preserves nonnegativity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-factor-gram"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_gram"),
                H("Ordinary real Gram equals the literal target"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The thirteen-column real matrix times its transpose equals the rational target mapped into the real numbers. This is an equality of mathlib matrices, not only a numerical fit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("counterexample"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderElevenReal.counterexample"),
                H("A rational completely positive matrix with no rational factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ordinary nonnegative real factor exists, while the native arbitrary-width nonfactorization theorem excludes every finite nonnegative rational matrix factor of exactly the same order-eleven target. No claim of least possible order or a new global resolution of the already-disproved general rational complete-positivity conjecture is made."))), DescribeRole.Theorem)
        )));
}
