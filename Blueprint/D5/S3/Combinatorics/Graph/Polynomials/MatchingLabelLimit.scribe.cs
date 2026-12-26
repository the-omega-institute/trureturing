using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class MatchingLabelLimitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite label averages converge pointwise to the uniform determinant average of equation (13).",
        H("Limit of finite label evaluations"),
        Blocks(
            Describe.Lean(DescribeId.Create("pointwise-label-limit"),
                DeclarationHandle.Create(Prefix + "tendsto_paperMatrix_average"),
                H("Pointwise convergence to the uniform labelling average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct labels, replacing each label by its increasing rank preserves the matrix entries. Every bijective ranking has the same number of embeddings into the available labels. A union bound over unordered vertex pairs bounds the fraction of colliding maps by the number of pairs divided by the label count. A uniform determinant bound at each fixed complex point then gives evaluation convergence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("label-indexed-evaluation"),
                DeclarationHandle.Create(Prefix + "eval_bijectiveLabelPolynomial_eq_paperAverage"),
                H("The limit polynomial in label coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reindex the vertex-indexed matrix along the labelling equivalence in both rows and columns. This gives equation (13) at the complex evaluation point and with s equal to the imaginary unit. The determinant is invariant under this simultaneous reindexing. The normalization is the factorial of the vertex count."))),
                DescribeRole.Theorem))));
}
