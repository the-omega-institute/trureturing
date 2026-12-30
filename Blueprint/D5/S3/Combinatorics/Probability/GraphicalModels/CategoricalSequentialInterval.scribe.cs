using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class CategoricalSequentialIntervalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalSequentialInterval", H("Sequential intervals for finite running-intersection categorical tables"), Blocks(
            Describe.Lean(DescribeId.Create("actual-running-sequential-interval"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/CategoricalSequentialInterval.actual_running_sequential_interval"),
                H("All feasible prefixes have interval-valued next-cell counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite categorical model obtained from one full facet by successively adjoining Cartesian coordinates along a separator read from one earlier facet has the sequential interval property under its recursively ordered literal cells. This is the running-intersection model used in the paper-level resolution of Chen–Dinwoodie–Sullivant's 2006 decomposable graphical-model conjecture (Annals of Statistics 34(1), §7, p. 543). Each actual marginal is the protected FixedAlphabetMarkov marginal. The proof uses feasible square-free quadratic lifts matched by the separator, true pure-lex descent, unique terminal separator transportation tables, finite well-founded descent and exact zero-prefix invariance after subtracting the fixed prefix. The conclusion holds for every actual feasible pair, next cell and intermediate integer, without assumed connectivity or irreducibility. The graph-to-running-intersection presentation supplies the usual chordal-model equivalence at paper level; this theorem is not a native graph-theoretic recognition result, not an arbitrary-order or arbitrary-structural-zero statement, and not an LP computation of interval endpoints."))),
                DescribeRole.Theorem)
        )));
}
