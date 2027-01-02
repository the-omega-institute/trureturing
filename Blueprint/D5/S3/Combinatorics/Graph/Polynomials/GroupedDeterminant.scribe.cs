using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class GroupedDeterminantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grouped diagonal coefficients select principal minors and preserve upper-half-plane nonvanishing.",
        H("Grouped diagonal determinants"),
        Blocks(
            Describe.Lean(DescribeId.Create("grouped-principal-minors"),
                DeclarationHandle.Create(Prefix + "grouped_diag_coeff"),
                H("Coefficients select surviving principal minors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the determinant expansion, a chosen diagonal variable deletes its row and column. If several diagonal entries share a variable, its exponent counts the deleted indices of that block. The coefficient is the sum of the principal determinants indexed by all survivor sets satisfying the prescribed counts."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hermitian-block-nonvanishing"),
                DeclarationHandle.Create(Prefix + "blockSlice_ne_zero"),
                H("Nonvanishing after grouped coefficient extraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive imaginary diagonal makes a Hermitian matrix invertible by testing a putative kernel vector against its conjugate. Freezing the other variables leaves a univariate polynomial in the current block variable. Its leading coefficient is the previous slice with that block deleted. The Gauss–Lucas theorem then controls derivatives up to the exact degree, so extracting a coefficient preserves nonvanishing at the shifted evaluation point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("real-rooted-evaluation-limit"),
                DeclarationHandle.Create(Prefix + "limit_real_rooted_of_eval_tendsto"),
                H("Closure under pointwise evaluation limits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a monic polynomial with only real roots, the norm of its value at a complex point is at least the absolute imaginary part raised to the degree. A sequence of fixed degree gives the same lower bound at the limit of the evaluations."))),
                DescribeRole.Theorem))));
}
