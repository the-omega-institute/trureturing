using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class IntegralShellGramDivisorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common maximal-minor divisor gives an arithmetic lower bound for the integral Gram determinant.",
        H("Integral shell Gram divisor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-shell-gram-divisor-and-size"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor.gram_divisor_and_size"),
                H("Square divisibility and the nonzero Gram lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Cauchy–Binet expands the integer Gram determinant into the sum of the squares of all maximal row minors. A common integer divisor d of the minors therefore gives a divisor d² of the determinant.")),
                    Paragraph(Text("If at least one minor is nonzero, write that minor as d times a nonzero integer. The integer quotient has square at least one. Its corresponding nonnegative summand is at least d² and bounds the entire sum below.")),
                    Paragraph(Text("This supplies the arithmetic side of the common-determinant comparison for normalized integral ray shells, before the geometric spectral estimate is applied."))),
                DescribeRole.Theorem))));
}
