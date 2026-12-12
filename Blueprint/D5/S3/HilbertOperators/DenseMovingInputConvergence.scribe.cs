using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class DenseMovingInputConvergenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform boundedness and a dense family of moving input approximants imply pointwise convergence.",
        H("Dense moving-input convergence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tendsto-of-dense-moving-inputs"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/DenseMovingInputConvergence.tendsto_of_dense_moving_inputs"),
                H("Strong convergence from dense moving graph inputs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a uniformly bounded family of continuous linear maps between normed spaces, suppose each input in a dense set admits approximating inputs along the filter whose images converge to the target image. The family then converges at every fixed input.")),
                    Paragraph(Text("The operator norm bound first transfers image convergence from moving inputs to fixed inputs. Equicontinuity makes the convergence set closed, and density makes it the entire domain.")),
                    Paragraph(Text("This is the bounded-map step of the graph-core strong-resolvent convergence argument."))),
                DescribeRole.Theorem)
        ), []));
}
