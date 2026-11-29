using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirFifthGramDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-casimir-fifth-gram-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fifth ordinary Casimir Gram at central charge 48",
        H("The fifth ordinary Casimir Gram at central charge 48"),
        Blocks(
            Paragraph(Text("The scalar and Gram identity are due to lexa-ms, C48CasimirTrace.lean at 7f6ae0509112399e778a4d31e90b106e2aa3162d.")),
            Paragraph(Text("The calculation uses the weight-ten vacuum table and paired ordinary binomial moment from "),
                Ref("D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram"), Text(".")),
            DescribeDeclaration("fifthCrossingScalar", "The fifth crossing scalar",
                "The scalar is −p(p−4)(12859p³−144814p²+541669p−671754)/1440.",
                DescribeRole.Definition),
            DescribeDeclaration("fifthCrossingScalar_ne_zero", "Nonvanishing at integral weights at least five",
                "Writing p=5+n gives the cubic 12859n³+48071n²+57954n+23616, which is strictly positive for natural n. Both linear factors are nonzero."),
            DescribeDeclaration("fifth_crossing_binomial", "The fifth binomial combination of vacuum scalars",
                "The vacuum scalars of weights five through ten with coefficients 1, 5, 10, 10, 5, 1 sum to the fifth scalar."),
            DescribeDeclaration("all_weight_ordinary_gram_drop_two", "The fifth ordinary Gram at every integral weight at least five",
                "Assume weight-ten Casimir vacuum membership and a primary basis of size 42,987,519. For a highest-weight input of grade and weight p≥5 and a highest-weight test vector, sum the paired lowering modes on the dual basis and basis over intermediate grades 3≤k≤p−2. At drop s=p−k use the sum of the coefficients choosing four from s+2 and s+1. This equals minus the fifth scalar times the external pairing."),
            DescribeDeclaration("all_weight_lower_products_span_drop_two", "Projected lower products span the tested primary subspace",
                "Let the form restrict nondegenerately to a highest-weight subspace of grade and weight p≥5. Given a linear projection from grade p preserving the pairing against that subspace, the projected products of the weight-three basis with states of grades 3≤k≤p−2 span the subspace. The odd adjoint converts the fifth Gram to a weighted sum of these products, and division by the nonzero scalar recovers each primary."))));
}
