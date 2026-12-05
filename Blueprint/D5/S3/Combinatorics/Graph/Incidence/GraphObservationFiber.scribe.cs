using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;

internal sealed class GraphObservationFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Edge differences, pinned vertex values, and a total sum give an exact description of the ambiguity in a vertex function.",
        H("Fibers of graph observations"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph-observation-fiber"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.observation_fiber_iff_existsUnique"),
                H("The component constants"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two functions with the same edge differences differ by a unique constant on each connected component. Equal pinned values make the constant zero on each component meeting the pin set. The total-sum condition imposes one relation, with each constant weighted by the number of vertices in its component. A component of size divisible by the characteristic has weight zero.")),
                    Paragraph(Text("For the five core axes in the signed Q9 reduction, changes to upper coefficients on a core pair are signed multiples of the difference between two core potentials. Observing one such coefficient fixes an edge difference. Observing a coefficient on one core axis and all four outside axes pins a vertex value. The theorem applies after this exterior-algebra representation is established."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("connected-observation-uniqueness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber.eq_of_connected_edge_differences_and_sum"),
                H("Reconstruction on a connected graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the vertex count is nonzero in the coefficient field, observations on a connected graph and the total sum determine the vertex function. For the five core axes over the field of order three, a spanning tree of observed pair differences suffices."))),
                DescribeRole.Theorem))));
}
