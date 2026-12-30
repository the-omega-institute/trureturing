using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class QuadraticMidpointInjectivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a vector-valued quadratic on real normed spaces, derivative kernels characterize collisions.",
        H("Quadratic injectivity and the midpoint derivative"),
        Blocks(
            Describe.Lean(DescribeId.Create("quadratic-open-convex-injectivity"),
                DeclarationHandle.Create(Owner + "open_convex_injective_iff"),
                H("Injectivity on an open convex set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a continuous bilinear map and add continuous linear and constant terms to its diagonal. On any open convex subset of the real normed domain, the resulting quadratic is injective exactly when its Fréchet derivative is injective at every point of the subset. The empty subset is included.")),
                    Paragraph(Text("At a given point the derivative adds the two bilinear evaluations with one argument fixed there, together with the linear term. The difference of two quadratic values is exactly this derivative at their midpoint applied to their difference. Conversely, a nonzero kernel direction gives distinct points symmetric about its center with equal values. Scaling the direction puts both points in any given neighborhood of the center."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quadratic-local-injectivity"),
                DeclarationHandle.Create(Owner + "locally_injective_iff"),
                H("Injectivity on a neighborhood"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("When the domain is finite-dimensional, the quadratic is injective on some neighborhood of a given point exactly when its Fréchet derivative at that point is injective. The codomain can have arbitrary dimension.")),
                    Paragraph(Text("The derivative varies continuously as a continuous linear map. Injective continuous linear maps from a finite-dimensional domain form an open set in the operator norm topology. Thus an injective derivative stays injective on a sufficiently small ball, where the open convex criterion applies."))),
                DescribeRole.Theorem)),
        []));
}
