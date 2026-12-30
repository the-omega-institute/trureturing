using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class CategoricalCliqueSequentialIntervalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalCliqueSequentialInterval", H("Sequential intervals on literal maximal-clique graphical margins"), Blocks(
            Describe.Lean(DescribeId.Create("actual-decomposable-graph-sequential-interval"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/CategoricalCliqueSequentialInterval.actual_decomposable_graph_sequential_interval"),
                H("Chen–Dinwoodie–Sullivant sequential intervals for actual decomposable graphical models"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite actual simple graph whose maximal-clique sets admit a running-intersection ordering, and arbitrary finite nonempty vertex alphabets, there exists an order on the full dependent product of vertex assignments for which every feasible integer next-cell count between two feasible extremes is attained while preserving every actual maximal-clique marginal and all earlier cell values. The proof builds the literal recursive Cartesian presentation via a verified assignment bijection at each facet, factors each separator through an earlier facet readout, identifies both directions of the readout fibre relation, and transports the exact protected categorical sequential-interval result back to the full graph table. It resolves the original decomposable graphical-model formulation in Chen–Dinwoodie–Sullivant, Annals of Statistics 34 (2006), §7 p.543. Decomposability is expressed by its maximal-clique running-intersection presentation; this module does not separately prove the graph-theoretic equivalence with chordality or provide an algorithm recognizing a chordal graph. No arbitrary cell order, additional structural zeros or LP endpoint claim."))),
                DescribeRole.Theorem)
        )));
}
