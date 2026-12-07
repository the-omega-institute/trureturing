using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class UniformOrderPolytopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized order-polytope volume satisfies the marked-slice moment identities.",
        H("Variance under normalized order-polytope volume"),
        Blocks(Describe.Lean(
            DescribeId.Create("variance-le-window-of-uniform-orderpolytope"),
            DeclarationHandle.Create(Module + ".variance_le_window_of_uniform_orderPolytope"),
            H("Variance under normalized order-polytope volume"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("The order polytope consists of monotone real functions with every coordinate in the "
                        + "closed unit interval. Positive finite Lebesgue volume supplies a probability measure. "
                        + "Splitting off the marked coordinate preserves volume, and every interior marked slice "
                        + "has positive volume. Fubini's theorem on the insertion interval gives both gap means "
                        + "and the quadratic gap identity required for the normalized variance estimate."))),
            DescribeRole.Theorem))));
}
